import PanZk.Zkvm.TransparentClosingSpec
import Dsig.Verifier.ClaimBatchSpec

/-! # The closing step computes the layout's tiling weight

`TransparentClosing.tilingWeight` computes, with constants folded (`Co`), the
tiling weight `t_k` of a claim at the batch point; `pieceSelectors` the
pieces' selector factors it reads. This file proves that they compute
`Dsig.Verifier.ClaimBatchSpec.Shape.weight` (`Layout::terms` and
`Term::weight_at`, the weight `ClaimBatchSpec.shape_claim_batch_sound` is
about) of the layout the closing parameters spell (`layout`), and so
instantiates `TransparentClosingSpec.TilingSpec`.

* The constant-folded operations (`coMul_spec`, `coNot_spec`, `coAdd_spec`,
  `coEqV_spec`) return a `Co` standing for the product, `1 + x`, the sum and
  `1 + x + r`.
* `eqBits_spec`: `eqBits acc z k` stands for `acc · Π_i (z_i if bit i of k
  else 1 + z_i)` (`eqKj`), also when it stops early on a constant coordinate
  that differs from its bit; `eqKj_eqAt`: that product is `Tiling.eqAt` for
  `k < 2 ^ |z|`.
* `prefixEq_spec`: `prefixEq` stands for `Tiling.prefixW` and `Tiling.eqAt`.
* `pieceSelectors_spec`: each piece's register holds `eq(ρ_{≥ vars}, sel)`.
* `pieceWeight_spec`, `loop_model`: a piece's coefficient and point are
  `Tiling.pieceWeight` and `Tiling.piecePoint` of its axes and covers.
* `tilingWeight_spec`: the program stands for `twVal`, per segment its
  factor times, per piece, its weight, the shared lane factor
  `eq(z_{<6}, ρ_{<6})`, `eq` of its point and its selector factor, with the
  segments and pieces whose constant factor is zero skipped.
* `twVal_eq`: **`twVal` is `Shape.weight` of `layout C`**, the layout the
  parameters spell, when `Closing.ok` accepts them; `closingTiling` is then
  `TilingSpec` for that weight, and `layout_wf` the layout's well-formedness
  that `ClaimBatchSpec.shape_claim_batch_sound` requires. -/

namespace PanZk.Zkvm.TransparentClosingTiling

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentClosing PanZk.Zkvm.TransparentClosingSpec
open Dsig.BinField Dsig.Spine

set_option autoImplicit false

variable {F : ChallengeField}

variable {S : Streams}

/-! ## Constant-folded arithmetic -/

/-- A computation of a `Co` that checks nothing, keeps both positions and
returns a `Co` standing for `x`. -/
def CoSpec (S : Streams) (s : St F) (m : VM F Co) (x : F.E) : Prop :=
  Spec S s m True (fun c s' => CoHolds S s' c x ∧ Same s s')

theorem bitc_false : bitc (F := F) false = 0 := rfl
theorem bitc_true : bitc (F := F) true = 1 := rfl

theorem Spec.map' {α β : Type} {s : St F} {m : VM F α} (f : α → β) {c : Prop} {Q : β → St F → Prop}
    (h : Spec S s m c (fun a s' => Q (f a) s')) : Spec S s (f <$> m) c Q := h

theorem coVal_spec {s : St F} {m : VM F V} {x : F.E} (hm : Spec S s m True (Val S s x)) :
    CoSpec S s (Co.val <$> m) x :=
  Spec.map' _ (hm.conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2⟩)

theorem coPure {s : St F} (h : Inv S s) {c : Co} {x : F.E} (hc : CoHolds S s c x) : CoSpec S s (pure c) x :=
  Spec.pure h c ⟨hc, rfl, rfl⟩

theorem lin1_spec {s : St F} (h : Inv S s) (c : F.E) {v : V} {x : F.E} (hv : Holds S s v x) :
    Spec S s (TransparentVm.lin c [(v, 1)]) True (Val S s (c + x)) := by
  refine (lin_spec' h c (.cons hv .nil)).conseq Iff.rfl fun _ _ _ hq => ?_
  have e : ([(v, (1 : F.E))].zip [x]).foldl (fun acc p => acc + p.1.2 * p.2) c = c + x := by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]; grind
  rw [e] at hq; exact hq

theorem lin2_spec {s : St F} (h : Inv S s) (c : F.E) {v w : V} {x y : F.E} (hv : Holds S s v x)
    (hw : Holds S s w y) : Spec S s (TransparentVm.lin c [(v, 1), (w, 1)]) True (Val S s (c + x + y)) := by
  refine (lin_spec' h c (.cons hv (.cons hw .nil))).conseq Iff.rfl fun _ _ _ hq => ?_
  have e : ([(v, (1 : F.E)), (w, 1)].zip [x, y]).foldl (fun acc p => acc + p.1.2 * p.2) c = c + x + y := by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]; grind
  rw [e] at hq; exact hq

theorem coMul_spec {s : St F} (h : Inv S s) {a b : Co} {x y : F.E} (ha : CoHolds S s a x)
    (hb : CoHolds S s b y) : CoSpec S s (a.mul b) (x * y) := by
  cases a with
  | bit ba =>
    have hx : x = bitc ba := ha
    cases ba with
    | false => exact coPure h (show x * y = bitc false by rw [hx, bitc_false]; grind)
    | true => exact coPure h (by rw [hx, bitc_true, show (1 : F.E) * y = y by grind]; exact hb)
  | val va =>
    cases b with
    | bit bb =>
      have hy : y = bitc bb := hb
      cases bb with
      | false => exact coPure h (show x * y = bitc false by rw [hy, bitc_false]; grind)
      | true => exact coPure h (by rw [hy, bitc_true, show x * (1 : F.E) = x by grind]; exact ha)
    | val vb => exact coVal_spec (mul_spec h ha hb)

theorem coNot_spec {s : St F} (h : Inv S s) {a : Co} {x : F.E} (ha : CoHolds S s a x) :
    CoSpec S s a.not (1 + x) := by
  cases a with
  | bit b =>
    have hx : x = bitc b := ha
    cases b
    · exact coPure h (show 1 + x = bitc true by rw [hx, bitc_false, bitc_true]; grind)
    · exact coPure h (show 1 + x = bitc false by rw [hx, bitc_false, bitc_true]; grind)
  | val v => exact coVal_spec (lin1_spec h 1 ha)

theorem coAdd_spec {s : St F} (h : Inv S s) {a b : Co} {x y : F.E} (ha : CoHolds S s a x)
    (hb : CoHolds S s b y) : CoSpec S s (a.add b) (x + y) := by
  cases a with
  | bit ba =>
    have hx : x = bitc ba := ha
    cases ba
    · exact coPure h (by rw [hx, bitc_false, show (0 : F.E) + y = y by grind]; exact hb)
    · have := coNot_spec h hb; rw [hx, bitc_true]; exact this
  | val va =>
    cases b with
    | bit bb =>
      have hy : y = bitc bb := hb
      cases bb
      · exact coPure h (by rw [hy, bitc_false, show x + (0 : F.E) = x by grind]; exact ha)
      · have := coNot_spec h ha; rw [hy, bitc_true, show x + (1 : F.E) = 1 + x by grind]; exact this
    | val vb => exact coVal_spec (add_spec h ha hb)

/-- `eq(c, r) = 1 + c + r`. -/
theorem coEqV_spec {s : St F} (h : Inv S s) {c : Co} {x : F.E} {r : V} {ρ : F.E}
    (hc : CoHolds S s c x) (hr : Holds S s r ρ) : CoSpec S s (c.eqV r) (1 + x + ρ) := by
  cases c with
  | bit b =>
    have hx : x = bitc b := hc
    cases b
    · rw [hx, bitc_false, show (1 : F.E) + 0 + ρ = 1 + ρ by grind]; exact coVal_spec (lin1_spec h 1 hr)
    · rw [hx, bitc_true, show (1 : F.E) + 1 + ρ = ρ by grind]; exact coPure h hr
  | val v => exact coVal_spec (lin2_spec h 1 hc hr)

/-! ## `eqBits` -/

/-- `Π_t (x_t if bit j + t of k, else 1 + x_t)`. -/
def eqKj (k : Nat) : List F.E → Nat → F.E
  | [], _ => 1
  | x :: xs, j => (if k.testBit j then x else 1 + x) * eqKj k xs (j + 1)

theorem eqBits_loop (k : Nat) (body : Co × Nat → Co → VM F (ForInStep Co))
    (hbody : ∀ (c : Co) (i : Nat) (acc : Co) (x a : F.E) (s : St F), Inv S s → CoHolds S s c x →
      CoHolds S s acc a → Spec S s (body (c, i) acc) True (fun r s' => ∃ acc', r = .yield acc' ∧
        CoHolds S s' acc' (a * (if k.testBit i then x else 1 + x)) ∧ Same s s')) :
    ∀ (z : List Co) (zv : List F.E) (j : Nat) (acc : Co) (a : F.E) (s : St F), Inv S s →
      All₂ (CoHolds S s) z zv → CoHolds S s acc a → CoSpec S s (forIn (z.zipIdx j) acc body) (a * eqKj k zv j)
  | [], zv, j, acc, a, s, h, hz, ha => by
    cases hz
    rw [List.zipIdx_nil, List.forIn_nil]
    exact coPure h (by show CoHolds S s acc (a * 1); rw [show a * (1 : F.E) = a by grind]; exact ha)
  | c :: z, zv, j, acc, a, s, h, hz, ha => by
    cases hz with
    | cons hc hz =>
    rename_i x xs
    rw [List.zipIdx_cons, List.forIn_cons]
    refine Spec.bindT (hbody c j acc x a s h hc ha) ?_
    rintro r s1 hE ⟨acc', rfl, hacc, hc1, he1⟩
    refine (eqBits_loop k body hbody z xs (j + 1) acc' _ s1 hE.inv (CoL.mono hE hz) hacc).conseq Iff.rfl ?_
    rintro r' s2 _ ⟨hr, hc2, he2⟩
    refine ⟨?_, hc2.trans hc1, he2.trans he1⟩
    have e : a * eqKj k (x :: xs) j = a * (if k.testBit j then x else 1 + x) * eqKj k xs (j + 1) := by
      rw [eqKj]; grind
    rw [e]; exact hr

theorem eqKj_zero (k : Nat) : ∀ (zv : List F.E) (j i : Nat), i < zv.length →
    (if k.testBit (j + i) then zv.getD i 0 else 1 + zv.getD i 0) = 0 → eqKj k zv j = 0
  | [], _, _, hi, _ => absurd hi (by simp)
  | x :: xs, j, 0, _, h0 => by
    rw [Nat.add_zero, List.getD_cons_zero] at h0
    rw [eqKj, h0]; grind
  | x :: xs, j, i + 1, hi, h0 => by
    rw [List.getD_cons_succ, show j + (i + 1) = j + 1 + i by omega] at h0
    rw [eqKj, eqKj_zero k xs (j + 1) i (by simp at hi; omega) h0]; grind

/-- **`eqBits`** stands for `acc · eqKj k z 0`. -/
theorem eqBits_spec {s : St F} (h : Inv S s) {acc : Co} {a : F.E} {z : List Co} {zv : List F.E}
    (ha : CoHolds S s acc a) (hz : All₂ (CoHolds S s) z zv) (k : Nat) :
    CoSpec S s (eqBits acc z k) (a * eqKj k zv 0) := by
  unfold eqBits
  dsimp only
  split
  · simp only [Bool.or_true, ↓reduceIte]
    refine coPure (c := Co.bit false) h ?_
    show a * eqKj k zv 0 = bitc false
    have hx : a = bitc false := ha
    rw [hx, bitc_false]; grind
  · simp only [Bool.or_false]
    split
    · rename_i hd
      refine coPure (c := Co.bit false) h ?_
      show a * eqKj k zv 0 = bitc false
      rw [bitc_false]
      obtain ⟨⟨c, i⟩, hm, hp⟩ := List.any_eq_true.mp hd
      have hmi := List.mem_zipIdx hm
      obtain ⟨-, hi, hci⟩ := hmi
      simp only [Nat.zero_add, Nat.sub_zero] at hi hci
      cases c with
      | val v => simp at hp
      | bit b =>
        have hb : b ≠ k.testBit i := by simpa using hp
        have hv := All₂.getD hz (Co.bit false) 0 i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← hci] at hv
        have hx : zv.getD i 0 = bitc b := hv
        rw [eqKj_zero k zv 0 i (by rw [← All₂.length hz]; exact hi) (by
          rw [Nat.zero_add, hx]
          cases b <;> cases hk : k.testBit i <;> simp_all [bitc] <;> grind)]
        grind
    · refine Spec.bindT (eqBits_loop k _ ?_ z zv 0 acc a s h hz ha) ?_
      · intro c i acc' x a' s' h' hc hacc
        by_cases hb : k.testBit i = true
        · simp only [hb, ↓reduceIte]
          refine Spec.bindT (coPure h' hc) ?_
          rintro d s1 hE1 ⟨hd, hc1, he1⟩
          refine Spec.bindT (coMul_spec hE1.inv (hacc.mono hE1) hd) ?_
          rintro m s2 hE2 ⟨hm, hc2, he2⟩
          exact Spec.pure hE2.inv _ ⟨m, rfl, hm, hc2.trans hc1, he2.trans he1⟩
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine Spec.bindT (coNot_spec h' hc) ?_
          rintro d s1 hE1 ⟨hd, hc1, he1⟩
          refine Spec.bindT (coMul_spec hE1.inv (hacc.mono hE1) hd) ?_
          rintro m s2 hE2 ⟨hm, hc2, he2⟩
          exact Spec.pure hE2.inv _ ⟨m, rfl, hm, hc2.trans hc1, he2.trans he1⟩
      · rintro r s1 hE ⟨hr, hc1, he1⟩
        exact Spec.pure hE.inv _ ⟨hr, hc1, he1⟩

/-- **`eqKj` is `Tiling.eqAt`** for an index below `2 ^ |z|`, the bits read from `j`. -/
theorem eqKj_eqAt (k : Nat) : ∀ (zv : List F.E) (j : Nat), k / 2 ^ j < 2 ^ zv.length →
    eqKj k zv j = Tiling.eqAt zv (k / 2 ^ j)
  | [], j, hk => by
    have : k / 2 ^ j = 0 := by simpa using hk
    rw [this]; rfl
  | x :: xs, j, hk => by
    have hd : k / 2 ^ j / 2 = k / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [eqKj, eqKj_eqAt k xs (j + 1) (by rw [← hd]; simp [Nat.pow_succ] at hk; omega)]
    show _ = (if k / 2 ^ j % 2 = 1 then x else 1 - x) * Tiling.eqAt xs (k / 2 ^ j / 2)
    rw [hd, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h1 : k / 2 ^ j % 2 = 1
    · simp only [h1, decide_true, ↓reduceIte]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; grind

/-! ## `prefixEq` -/

theorem prefixW_cons (x : F.E) (xs : List F.E) (n : Nat) :
    Tiling.prefixW (x :: xs) n =
      if n % 2 = 1 then Tiling.prefixW xs (n / 2) + (1 + x) * Tiling.eqAt xs (n / 2) else Tiling.prefixW xs (n / 2) := by
  show (if n % 2 = 1 then Tiling.prefixW xs (n / 2) + (1 - x) * Tiling.eqAt xs (n / 2) else _) = _
  split <;> grind

theorem eqAt_cons (x : F.E) (xs : List F.E) (n : Nat) :
    Tiling.eqAt (x :: xs) n = (if n % 2 = 1 then x else 1 + x) * Tiling.eqAt xs (n / 2) := by
  show (if n % 2 = 1 then x else 1 - x) * Tiling.eqAt xs (n / 2) = _
  split <;> grind

/-- **`prefixEq`** stands for `(Tiling.prefixW z n, Tiling.eqAt z n)`. -/
theorem prefixEq_spec : ∀ {s : St F} (z : List Co) (zv : List F.E) (n : Nat), Inv S s →
    All₂ (CoHolds S s) z zv →
    Spec S s (prefixEq z n) True (fun pe s' => CoHolds S s' pe.1 (Tiling.prefixW zv n) ∧
      CoHolds S s' pe.2 (Tiling.eqAt zv n) ∧ Same s s')
  | s, [], _, n, h, hz => by
    cases hz
    refine Spec.pure h _ ?_
    by_cases hn : n = 0
    · subst hn; exact ⟨rfl, rfl, rfl, rfl⟩
    · have hb : (n == 0) = false := by simpa using hn
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by show (if n = 0 then _ else _) = bitc true; rw [ite_eq_right hn]; rfl,
        by show (if n = 0 then _ else _) = bitc false; rw [ite_eq_right hn]; rfl, rfl, rfl⟩
  | s, c :: z, _, n, h, hz => by
    cases hz with
    | cons hc hz =>
    rename_i x xs
    show Spec S s (prefixEq z (n / 2) >>= fun pe => _) _ _
    refine Spec.bindT (prefixEq_spec z xs (n / 2) h hz) ?_
    rintro ⟨p, e⟩ s1 hE1 ⟨hp, he, hc1, he1⟩
    have hc1' := hc.mono hE1
    rw [prefixW_cons, eqAt_cons]
    by_cases hn : n % 2 = 1
    · have hb : (n % 2 == 1) = true := by simpa using hn
      simp only [↓reduceIte, hn]
      refine Spec.bindT (coNot_spec hE1.inv hc1') ?_
      rintro d s2 hE2 ⟨hd, hc2, he2⟩
      refine Spec.bindT (coMul_spec hE2.inv hd (he.mono hE2)) ?_
      rintro m s3 hE3 ⟨hm, hc3, he3⟩
      refine Spec.bindT (coAdd_spec hE3.inv ((hp.mono hE2).mono hE3) hm) ?_
      rintro q s4 hE4 ⟨hq, hc4, he4⟩
      refine Spec.bindT (coMul_spec hE4.inv (((hc1'.mono hE2).mono hE3).mono hE4)
        (((he.mono hE2).mono hE3).mono hE4)) ?_
      rintro m2 s5 hE5 ⟨hm2, hc5, he5⟩
      refine Spec.pure hE5.inv _ ⟨hq.mono hE5, hm2, ?_, ?_⟩
      · rw [hc5, hc4, hc3, hc2, hc1]
      · rw [he5, he4, he3, he2, he1]
    · have hb : (n % 2 == 1) = false := by simpa using hn
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hn]
      refine Spec.bindT (coNot_spec hE1.inv hc1') ?_
      rintro d s2 hE2 ⟨hd, hc2, he2⟩
      refine Spec.bindT (coMul_spec hE2.inv hd (he.mono hE2)) ?_
      rintro m s3 hE3 ⟨hm, hc3, he3⟩
      refine Spec.pure hE3.inv _ ⟨(hp.mono hE2).mono hE3, hm, ?_, ?_⟩
      · rw [hc3, hc2, hc1]
      · rw [he3, he2, he1]

/-! ## Products, selectors and `eq` over two points -/

/-- `Π_i x_i`. -/
def prodL (xs : List F.E) : F.E := xs.foldr (· * ·) 1

theorem foldlM_mul_spec : ∀ {s : St F} (xs : List V) (xv : List F.E) (acc : V) (a : F.E), Inv S s →
    HoldsL S s xs xv → Holds S s acc a → Spec S s (xs.foldlM TransparentVm.mul acc) True (Val S s (a * prodL xv))
  | s, [], _, acc, a, h, hx, ha => by
    cases hx
    rw [List.foldlM_nil]
    exact Spec.pure h acc ⟨by rw [show a * prodL [] = a from by show a * 1 = a; grind]; exact ha, rfl, rfl⟩
  | s, x :: xs, _, acc, a, h, hx, ha => by
    cases hx with
    | cons h1 hxs =>
    rename_i y ys
    rw [List.foldlM_cons]
    refine Spec.bindT (mul_spec h ha h1) ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine (foldlM_mul_spec xs ys m _ hE.inv (HoldsL.mono hE hxs) hm).conseq Iff.rfl ?_
    rintro r s2 _ ⟨hr, hc2, he2⟩
    refine ⟨?_, hc2.trans hc, he2.trans he⟩
    rw [show a * prodL (y :: ys) = a * y * prodL ys from by show a * (y * prodL ys) = _; grind]
    exact hr

theorem prod_spec {s : St F} (h : Inv S s) {xs : List V} {xv : List F.E} (hx : HoldsL S s xs xv) :
    Spec S s (TransparentLinks.prod xs) True (Val S s (prodL xv)) := by
  cases hx with
  | nil => exact const_spec h 1
  | cons h1 hxs =>
    rename_i x y xs' ys
    refine (foldlM_mul_spec xs' ys x y h hxs h1).conseq Iff.rfl ?_
    rintro r s' _ hq
    rw [show y * prodL ys = prodL (y :: ys) from rfl] at hq
    exact hq

/-- The factors `x_t` or `1 + x_t` by the bits of `k` from `j`. -/
def facs (k : Nat) : List F.E → Nat → List F.E
  | [], _ => []
  | x :: xs, j => (if k.testBit j then x else 1 + x) :: facs k xs (j + 1)

theorem prodL_facs (k : Nat) : ∀ (xs : List F.E) (j : Nat), prodL (facs k xs j) = eqKj k xs j
  | [], _ => rfl
  | x :: xs, j => by
    show _ * prodL (facs k xs (j + 1)) = _
    rw [prodL_facs k xs (j + 1)]; rfl

theorem idxFactors_loop (k : Nat) (f : V × Nat → VM F V)
    (hf : ∀ (r : V) (i : Nat) (x : F.E) (s : St F), Inv S s → Holds S s r x →
      Spec S s (f (r, i)) True (Val S s (if k.testBit i then x else 1 + x))) :
    ∀ (pt : List V) (ρ : List F.E) (j : Nat) (s : St F), Inv S s → HoldsL S s pt ρ →
      Spec S s ((pt.zipIdx j).mapM f) True (fun fs s' => HoldsL S s' fs (facs k ρ j) ∧ Same s s')
  | [], _, j, s, h, hp => by
    cases hp
    rw [List.zipIdx_nil, List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | r :: pt, _, j, s, h, hp => by
    cases hp with
    | cons h1 hps =>
    rename_i x xs
    rw [List.zipIdx_cons, List.mapM_cons]
    refine Spec.bindT (hf r j x s h h1) ?_
    rintro g s1 hE ⟨hg, hc, he⟩
    refine Spec.bindT (idxFactors_loop k f hf pt xs (j + 1) s1 hE.inv (HoldsL.mono hE hps)) ?_
    rintro gs s2 hE2 ⟨hgs, hc2, he2⟩
    exact Spec.pure hE2.inv (g :: gs) ⟨.cons (hg.mono hE2) hgs, hc2.trans hc, he2.trans he⟩

/-- **A selector factor**: `prod (eqIndexFactors pt k)` holds `eqKj k ρ 0`. -/
theorem selector_spec {s : St F} (h : Inv S s) {pt : List V} {ρ : List F.E} (hp : HoldsL S s pt ρ) (k : Nat) :
    Spec S s (do TransparentLinks.prod (← TransparentLinks.eqIndexFactors pt k)) True (Val S s (eqKj k ρ 0)) := by
  refine Spec.bindT (idxFactors_loop k _ ?_ pt ρ 0 s h hp) ?_
  · intro r i x s' h' hr
    by_cases hb : k.testBit i = true
    · simp only [hb, ↓reduceIte]; exact Spec.pure h' r ⟨hr, rfl, rfl⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact lin1_spec h' 1 hr
  · rintro fs s1 hE ⟨hfs, hc, he⟩
    refine (prod_spec hE.inv hfs).conseq Iff.rfl ?_
    rintro v s2 _ ⟨hv, hc2, he2⟩
    exact ⟨by rw [prodL_facs] at hv; exact hv, hc2.trans hc, he2.trans he⟩

/-- `mapM` of a computation that checks nothing and keeps the positions. -/
theorem mapM_all {β γ : Type} (f : β → VM F γ) (R : γ → β → St F → Prop) (P : St F → Prop)
    (hR : ∀ g b s s' c, Ext S s s' c → R g b s → R g b s') (hP : ∀ s s' c, Ext S s s' c → P s → P s')
    (hf : ∀ b s, Inv S s → P s → Spec S s (f b) True (fun g s' => R g b s' ∧ Same s s')) :
    ∀ (l : List β) (s : St F), Inv S s → P s →
      Spec S s (l.mapM f) True (fun gs s' => All₂ (fun g b => R g b s') gs l ∧ Same s s')
  | [], s, h, _ => by
    rw [List.mapM_nil]; exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | b :: l, s, h, hp => by
    rw [List.mapM_cons]
    refine Spec.bindT (hf b s h hp) ?_
    rintro g s1 hE ⟨hg, hc, he⟩
    refine Spec.bindT (mapM_all f R P hR hP hf l s1 hE.inv (hP _ _ _ hE hp)) ?_
    rintro gs s2 hE2 ⟨hgs, hc2, he2⟩
    exact Spec.pure hE2.inv (g :: gs) ⟨.cons (hR _ _ _ _ _ hE2 hg) hgs, hc2.trans hc, he2.trans he⟩

theorem All₂.dropN {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {as : List α} {bs : List β}, All₂ R as bs →
    All₂ R (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ h => All₂.dropN n h

theorem All₂.takeN {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {as : List α} {bs : List β}, All₂ R as bs →
    All₂ R (as.take n) (bs.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h1 h => .cons h1 (All₂.takeN n h)

/-- A piece's selector factor `eq(ρ_{≥ vars}, sel)` at the batch point. -/
def selVal (ρ : List F.E) (p : Piece) : F.E := eqKj p.sel (ρ.drop p.vars) 0

/-- The selector registers of a tiling: one per piece, holding `selVal`. -/
def Sels (S : Streams) (segs : List TSeg) (ρ : List F.E) (sels : List (List V)) (s : St F) : Prop :=
  All₂ (fun row (seg : TSeg) => All₂ (fun v (p : Piece) => Holds S s v (selVal ρ p)) row seg.pieces) sels segs

theorem Sels.mono {segs : List TSeg} {ρ : List F.E} {sels : List (List V)} {s s' : St F} {c : Prop}
    (hE : Ext S s s' c) (h : Sels S segs ρ sels s) : Sels S segs ρ sels s' :=
  h.imp fun _ _ hr => hr.imp fun _ _ hv => hv.mono hE

/-- **`pieceSelectors`** holds every piece's `selVal`. -/
theorem pieceSelectorsSteps_spec {s : St F} (h : Inv S s) (segs : List TSeg) {pt : List V} {ρ : List F.E}
    (hp : HoldsL S s pt ρ) :
    Spec S s (pieceSelectorsSteps segs pt) True (fun sels s' => Sels S segs ρ sels s' ∧ Same s s') := by
  unfold pieceSelectorsSteps
  refine mapM_all _ (fun row seg s => All₂ (fun v (p : Piece) => Holds S s v (selVal ρ p)) row seg.pieces)
    (fun s => HoldsL S s pt ρ) (fun _ _ _ _ _ hE hr => hr.imp fun _ _ hv => hv.mono hE)
    (fun _ _ _ hE hp => HoldsL.mono hE hp) ?_ segs s h hp
  intro seg s1 h1 hp1
  refine mapM_all _ (fun v p s => Holds S s v (selVal ρ p)) (fun s => HoldsL S s pt ρ)
    (fun _ _ _ _ _ hE hv => hv.mono hE) (fun _ _ _ hE hp => HoldsL.mono hE hp) ?_ seg.pieces s1 h1 hp1
  intro p s2 h2 hp2
  refine (selector_spec h2 (All₂.dropN p.vars hp2) p.sel).conseq Iff.rfl ?_
  rintro v s3 _ ⟨hv, hc, he⟩
  exact ⟨hv, hc, he⟩

theorem pieceSelectors_spec {s : St F} (h : Inv S s) (segs : List TSeg) {pt : List V} {ρ : List F.E}
    (hp : HoldsL S s pt ρ) :
    Spec S s (pieceSelectors segs pt) True (fun sels s' => Sels S segs ρ sels s' ∧ Same s s') :=
  marked_spec _ _ _ _ (pieceSelectorsSteps_spec h segs hp) fun _ _ _ h => h

/-- `eq(x, r) = Π_t (1 + x_t + r_t)`, to the shorter point's length. -/
def eqP : List F.E → List F.E → F.E
  | x :: xs, r :: rs => (1 + x + r) * eqP xs rs
  | _, _ => 1

theorem eqP_loop (body : Co × V → Co → VM F (ForInStep Co))
    (hbody : ∀ (c : Co) (r : V) (w : Co) (x ρ a : F.E) (s : St F), Inv S s → CoHolds S s c x → Holds S s r ρ →
      CoHolds S s w a → Spec S s (body (c, r) w) True (fun q s' => ∃ w', q = .yield w' ∧
        CoHolds S s' w' (a * (1 + x + ρ)) ∧ Same s s')) :
    ∀ (z : List Co) (zv : List F.E) (rs : List V) (ρ : List F.E) (w : Co) (a : F.E) (s : St F),
      Inv S s → All₂ (CoHolds S s) z zv → HoldsL S s rs ρ → CoHolds S s w a →
      CoSpec S s (forIn (z.zip rs) w body) (a * eqP zv ρ)
  | [], _, _, _, w, a, s, h, hz, _, ha => by
    cases hz
    rw [List.zip_nil_left, List.forIn_nil]
    exact coPure h (by rw [show a * eqP [] _ = a from by show a * 1 = a; grind]; exact ha)
  | _ :: _, _, [], _, w, a, s, h, hz, hr, ha => by
    cases hz; cases hr
    rw [List.zip_nil_right, List.forIn_nil]
    exact coPure h (by rw [show a * eqP (_ :: _) [] = a from by show a * 1 = a; grind]; exact ha)
  | c :: z, _, r :: rs, _, w, a, s, h, hz, hr, ha => by
    cases hz with
    | cons hc hz =>
    cases hr with
    | cons hr hrs =>
    rename_i x xs ρ0 ρs
    rw [List.zip_cons_cons, List.forIn_cons]
    refine Spec.bindT (hbody c r w x ρ0 a s h hc hr ha) ?_
    rintro q s1 hE ⟨w', rfl, hw, hc1, he1⟩
    refine (eqP_loop body hbody z xs rs ρs w' _ s1 hE.inv (CoL.mono hE hz) (HoldsL.mono hE hrs) hw).conseq
      Iff.rfl ?_
    rintro q' s2 _ ⟨hq, hc2, he2⟩
    refine ⟨?_, hc2.trans hc1, he2.trans he1⟩
    rw [show a * eqP (x :: xs) (ρ0 :: ρs) = a * (1 + x + ρ0) * eqP xs ρs from by
      show a * ((1 + x + ρ0) * eqP xs ρs) = _; grind]
    exact hq

theorem eqP_foldlM (g : Co → Co × V → VM F Co)
    (hg : ∀ (c : Co) (r : V) (w : Co) (x ρ a : F.E) (s : St F), Inv S s → CoHolds S s c x → Holds S s r ρ →
      CoHolds S s w a → CoSpec S s (g w (c, r)) (a * (1 + x + ρ))) :
    ∀ (z : List Co) (zv : List F.E) (rs : List V) (ρ : List F.E) (w : Co) (a : F.E) (s : St F),
      Inv S s → All₂ (CoHolds S s) z zv → HoldsL S s rs ρ → CoHolds S s w a →
      CoSpec S s ((z.zip rs).foldlM g w) (a * eqP zv ρ)
  | [], _, _, _, w, a, s, h, hz, _, ha => by
    cases hz
    rw [List.zip_nil_left, List.foldlM_nil]
    exact coPure h (by rw [show a * eqP [] _ = a from by show a * 1 = a; grind]; exact ha)
  | _ :: _, _, [], _, w, a, s, h, hz, hr, ha => by
    cases hz; cases hr
    rw [List.zip_nil_right, List.foldlM_nil]
    exact coPure h (by rw [show a * eqP (_ :: _) [] = a from by show a * 1 = a; grind]; exact ha)
  | c :: z, _, r :: rs, _, w, a, s, h, hz, hr, ha => by
    cases hz with
    | cons hc hz =>
    cases hr with
    | cons hr hrs =>
    rename_i x xs ρ0 ρs
    rw [List.zip_cons_cons, List.foldlM_cons]
    refine Spec.bindT (hg c r w x ρ0 a s h hc hr ha) ?_
    rintro w' s1 hE ⟨hw, hc1, he1⟩
    refine (eqP_foldlM g hg z xs rs ρs w' _ s1 hE.inv (CoL.mono hE hz) (HoldsL.mono hE hrs) hw).conseq
      Iff.rfl ?_
    rintro q' s2 _ ⟨hq, hc2, he2⟩
    refine ⟨?_, hc2.trans hc1, he2.trans he1⟩
    rw [show a * eqP (x :: xs) (ρ0 :: ρs) = a * (1 + x + ρ0) * eqP xs ρs from by
      show a * ((1 + x + ρ0) * eqP xs ρs) = _; grind]
    exact hq

/-- The body `w ← w.mul (← c.eqV r)` of the `eq` products. -/
theorem eqStep_spec {s : St F} (h : Inv S s) {c w : Co} {r : V} {x ρ a : F.E} (hc : CoHolds S s c x)
    (hr : Holds S s r ρ) (hw : CoHolds S s w a) :
    CoSpec S s (do let d ← c.eqV r; w.mul d) (a * (1 + x + ρ)) := by
  refine Spec.bindT (coEqV_spec h hc hr) ?_
  rintro d s1 hE ⟨hd, hc1, he1⟩
  refine (coMul_spec hE.inv (hw.mono hE) hd).conseq Iff.rfl ?_
  rintro q s2 _ ⟨hq, hc2, he2⟩
  exact ⟨hq, hc2.trans hc1, he2.trans he1⟩

/-! ## A piece's weight and point -/

/-- The factor of a cover on the axis of `a` variables from position `pos` of `zv`. -/
def coverVal (zv : List F.E) (pos a : Nat) : Cover → F.E
  | .block f off => eqKj (off >>> f) (((zv.drop pos).take a).drop f) 0
  | .repeat live => 1 + Tiling.prefixW ((zv.drop pos).take a) live

/-- The free coordinates a cover adds to the piece's point. -/
def coverPt {α : Type} (z : List α) (pos a : Nat) : Cover → List α
  | .block f _ => ((z.drop pos).take a).take f
  | .repeat _ => []

def loopVal (zv : List F.E) : Nat → List (Nat × Cover) → F.E
  | _, [] => 1
  | pos, (a, cov) :: L => coverVal zv pos a cov * loopVal zv (pos + a) L

def loopPt {α : Type} (z : List α) : Nat → List (Nat × Cover) → List α
  | _, [] => []
  | pos, (a, cov) :: L => coverPt z pos a cov ++ loopPt z (pos + a) L

theorem All₂.append {α β : Type} {R : α → β → Prop} : ∀ {as cs : List α} {bs ds : List β}, All₂ R as bs →
    All₂ R cs ds → All₂ R (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h, h2 => .cons h1 (All₂.append h h2)

theorem loopPt_holds {s : St F} {z : List Co} {zv : List F.E} (hz : All₂ (CoHolds S s) z zv) :
    ∀ (pos : Nat) (L : List (Nat × Cover)), All₂ (CoHolds S s) (loopPt z pos L) (loopPt zv pos L)
  | _, [] => .nil
  | pos, (a, cov) :: L => by
    have hc : All₂ (CoHolds S s) (coverPt z pos a cov) (coverPt zv pos a cov) := by
      cases cov with
      | block f _ => exact All₂.takeN f (All₂.takeN a (All₂.dropN pos hz))
      | «repeat» _ => exact .nil
    exact All₂.append hc (loopPt_holds hz (pos + a) L)

theorem piece_loop (z : List Co) (zv : List F.E)
    (body : Nat × Cover → Co × List Co × Nat → VM F (ForInStep (Co × List Co × Nat)))
    (hbody : ∀ (a : Nat) (cov : Cover) (c : Co) (pt : List Co) (pos : Nat) (x : F.E) (s : St F), Inv S s →
      All₂ (CoHolds S s) z zv → CoHolds S s c x →
      Spec S s (body (a, cov) (c, pt, pos)) True (fun r s' => ∃ c', r = .yield (c', pt ++ coverPt z pos a cov, pos + a) ∧
        CoHolds S s' c' (x * coverVal zv pos a cov) ∧ Same s s')) :
    ∀ (L : List (Nat × Cover)) (c : Co) (pt : List Co) (pos : Nat) (x : F.E) (s : St F), Inv S s →
      All₂ (CoHolds S s) z zv → CoHolds S s c x →
      Spec S s (forIn L (c, pt, pos) body) True (fun r s' => CoHolds S s' r.1 (x * loopVal zv pos L) ∧
        r.2.1 = pt ++ loopPt z pos L ∧ Same s s')
  | [], c, pt, pos, x, s, h, _, hc => by
    rw [List.forIn_nil]
    exact Spec.pure h _ ⟨by show CoHolds S s c (x * 1); rw [show x * (1 : F.E) = x by grind]; exact hc,
      by simp [loopPt], rfl, rfl⟩
  | (a, cov) :: L, c, pt, pos, x, s, h, hz, hc => by
    rw [List.forIn_cons]
    refine Spec.bindT (hbody a cov c pt pos x s h hz hc) ?_
    rintro r s1 hE ⟨c', rfl, hc', hc1, he1⟩
    refine (piece_loop z zv body hbody L c' _ (pos + a) _ s1 hE.inv (CoL.mono hE hz) hc').conseq Iff.rfl ?_
    rintro q s2 _ ⟨hq1, hq2, hc2, he2⟩
    refine ⟨?_, ?_, hc2.trans hc1, he2.trans he1⟩
    · rw [show x * loopVal zv pos ((a, cov) :: L) = x * coverVal zv pos a cov * loopVal zv (pos + a) L from by
        show x * (coverVal zv pos a cov * loopVal zv (pos + a) L) = _; grind]
      exact hq1
    · rw [hq2, List.append_assoc]; rfl

/-- **`pieceWeight`** from a coefficient standing for `a0`: the coefficient
stands for `a0 · loopVal`, and the point is `loopPt`, over the axes and covers
from position 6 (the word's six coordinates come first). -/
theorem pieceWeight_spec {s : St F} (h : Inv S s) {acc : Co} {a0 : F.E} (ha : CoHolds S s acc a0)
    (axes : List Nat) (p : Piece) {z : List Co} {zv : List F.E} (hz : All₂ (CoHolds S s) z zv) :
    Spec S s (pieceWeight acc axes p z) True (fun r s' => CoHolds S s' r.1 (a0 * loopVal zv 6 (axes.zip p.covers)) ∧
      r.2 = loopPt z 6 (axes.zip p.covers) ∧ Same s s') := by
  unfold pieceWeight
  dsimp only
  refine Spec.bindT (piece_loop z zv _ ?_ (axes.zip p.covers) acc [] 6 a0 s h hz ha) ?_
  · intro a cov c pt pos x s1 h1 hz1 hc
    cases cov with
    | block f off =>
      refine Spec.bindT (eqBits_spec h1 hc (All₂.dropN f (All₂.takeN a (All₂.dropN pos hz1))) (off >>> f)) ?_
      rintro c' s2 hE ⟨hc', hc2, he2⟩
      exact Spec.pure hE.inv _ ⟨c', rfl, hc', hc2, he2⟩
    | «repeat» live =>
      refine Spec.bindT (prefixEq_spec _ _ live h1 (All₂.takeN a (All₂.dropN pos hz1))) ?_
      rintro ⟨pf, ef⟩ s2 hE2 ⟨hp, -, hc2, he2⟩
      refine Spec.bindT (coNot_spec hE2.inv hp) ?_
      rintro d s3 hE3 ⟨hd, hc3, he3⟩
      refine Spec.bindT (coMul_spec hE3.inv ((hc.mono hE2).mono hE3) hd) ?_
      rintro m s4 hE4 ⟨hm, hc4, he4⟩
      refine Spec.pure hE4.inv _ ⟨m, by simp [coverPt], hm, ?_, ?_⟩
      · rw [hc4, hc3, hc2]
      · rw [he4, he3, he2]
  · rintro r s1 hE ⟨hr1, hr2, hc1, he1⟩
    exact Spec.pure hE.inv _ ⟨hr1, by rw [hr2]; rfl, hc1, he1⟩

/-! ## The layout of the closing parameters -/

def convCover : Cover → Tiling.Cover
  | .block f off => .block f (off >>> f)
  | .repeat live => .rep live

/-- A piece's axes and covers as `Dsig.Spine.Tiling` reads them. -/
def convL (L : List (Nat × Cover)) : Tiling.Piece := L.map fun ac => (ac.1, convCover ac.2)

/-- What `Closing.ok` requires of an axis and its cover. -/
def AxisOk (ac : Nat × Cover) : Prop :=
  match ac.2 with
  | .block f off => f ≤ ac.1 ∧ off >>> f < 2 ^ (ac.1 - f)
  | .repeat _ => True

/-- **`loopVal` and `loopPt` are `Tiling.pieceWeight` and `Tiling.piecePoint`**
when every block's index fits its free variables and the point covers the axes. -/
theorem loop_model (zv : List F.E) : ∀ (L : List (Nat × Cover)) (pos : Nat), (∀ ac ∈ L, AxisOk ac) →
    pos + (L.map (·.1)).sum ≤ zv.length →
    loopVal zv pos L = Tiling.pieceWeight (convL L) (zv.drop pos) ∧
      loopPt zv pos L = Tiling.piecePoint (convL L) (zv.drop pos)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | (a, cov) :: L, pos, hok, hlen => by
    have hl : pos + a + (L.map (·.1)).sum ≤ zv.length := by simp at hlen; omega
    obtain ⟨ih1, ih2⟩ := loop_model zv L (pos + a) (fun ac h => hok ac (List.mem_cons_of_mem _ h)) hl
    have hd : (zv.drop pos).drop a = zv.drop (pos + a) := by rw [List.drop_drop]
    have ha := hok (a, cov) (List.mem_cons_self ..)
    cases cov with
    | block f off =>
      obtain ⟨hf, hoff⟩ := ha
      refine ⟨?_, ?_⟩
      · show coverVal zv pos a (.block f off) * loopVal zv (pos + a) L =
          Tiling.eqAt (((zv.drop pos).take a).drop f) (off >>> f) * Tiling.pieceWeight (convL L) ((zv.drop pos).drop a)
        rw [ih1, hd]
        congr 1
        show eqKj (off >>> f) _ 0 = _
        rw [eqKj_eqAt _ _ 0 (by
          simp only [Nat.pow_zero, Nat.div_one, List.length_drop, List.length_take]
          have : min a (zv.length - pos) = a := by omega
          rw [this]; exact hoff), Nat.pow_zero, Nat.div_one]
      · show coverPt zv pos a (.block f off) ++ loopPt zv (pos + a) L =
          ((zv.drop pos).take a).take f ++ Tiling.piecePoint (convL L) ((zv.drop pos).drop a)
        rw [ih2, hd]; rfl
    | «repeat» live =>
      refine ⟨?_, ?_⟩
      · show coverVal zv pos a (.repeat live) * loopVal zv (pos + a) L =
          (1 - Tiling.prefixW ((zv.drop pos).take a) live) * Tiling.pieceWeight (convL L) ((zv.drop pos).drop a)
        rw [ih1, hd]
        show (1 + _) * _ = _
        grind
      · show loopPt zv (pos + a) L = Tiling.piecePoint (convL L) ((zv.drop pos).drop a)
        rw [ih2, hd]

/-! ## `tilingWeight` -/

/-- `Σ_i x_i`. -/
def sumL (l : List F.E) : F.E := l.foldr (· + ·) 0

theorem sumL_zero {α : Type} (g : α → F.E) : ∀ (l : List α), sumL (l.map fun a => 0 * g a) = 0
  | [] => rfl
  | a :: l => by
    show 0 * g a + sumL (l.map fun a => 0 * g a) = 0
    rw [sumL_zero g l]; grind

/-- The shared lane factor is known when it has been computed. -/
def LaneOk (S : Streams) (lv : F.E) (lane : Option Co) (s : St F) : Prop :=
  ∀ l, lane = some l → CoHolds S s l lv

theorem LaneOk.mono {lv : F.E} {lane : Option Co} {s s' : St F} {c : Prop} (hE : Ext S s s' c)
    (h : LaneOk S lv lane s) : LaneOk S lv lane s' := fun l hl => (h l hl).mono hE

/-- A loop that adds `val b` to its total per element. -/
theorem sum_loop {α β : Type} (P : St F → Prop) (hP : ∀ s s' c, Ext S s s' c → P s → P s')
    (Rel : α → β → St F → Prop) (hRel : ∀ a b s s' c, Ext S s s' c → Rel a b s → Rel a b s')
    (lv : F.E) (val : β → F.E)
    (body : β × α → Option Co × Co → VM F (ForInStep (Option Co × Co)))
    (hbody : ∀ (b : β) (a : α) (lane : Option Co) (total : Co) (t : F.E) (s : St F), Inv S s → P s →
      Rel a b s → LaneOk S lv lane s → CoHolds S s total t →
      Spec S s (body (b, a) (lane, total)) True (fun r s' => ∃ lane' total', r = .yield (lane', total') ∧
        LaneOk S lv lane' s' ∧ CoHolds S s' total' (t + val b) ∧ Same s s')) :
    ∀ (bs : List β) (as : List α) (lane : Option Co) (total : Co) (t : F.E) (s : St F), Inv S s → P s →
      All₂ (fun a b => Rel a b s) as bs → LaneOk S lv lane s → CoHolds S s total t →
      Spec S s (forIn (bs.zip as) (lane, total) body) True (fun r s' => LaneOk S lv r.1 s' ∧
        CoHolds S s' r.2 (t + sumL (bs.map val)) ∧ Same s s')
  | [], _, lane, total, t, s, h, _, _, hl, ht => by
    rw [List.zip_nil_left, List.forIn_nil]
    exact Spec.pure h _ ⟨hl, by show CoHolds S s total (t + 0); rw [show t + (0 : F.E) = t by grind]; exact ht,
      rfl, rfl⟩
  | b :: bs, as, lane, total, t, s, h, hf, hr, hl, ht => by
    cases hr with
    | cons hr1 hrs =>
    rename_i a as'
    rw [List.zip_cons_cons, List.forIn_cons]
    refine Spec.bindT (hbody b a lane total t s h hf hr1 hl ht) ?_
    rintro r s1 hE ⟨lane', total', rfl, hl', ht', hc1, he1⟩
    refine (sum_loop P hP Rel hRel lv val body hbody bs as' lane' total' _ s1 hE.inv (hP _ _ _ hE hf)
      (hrs.imp fun _ _ h => hRel _ _ _ _ _ hE h) hl' ht').conseq Iff.rfl ?_
    rintro q s2 _ ⟨hq1, hq2, hc2, he2⟩
    refine ⟨hq1, ?_, hc2.trans hc1, he2.trans he1⟩
    rw [show t + sumL ((b :: bs).map val) = t + val b + sumL (bs.map val) from by
      show t + (val b + sumL (bs.map val)) = _; grind]
    exact hq2

section Values

variable (zv ρ : List F.E)

/-- `eq(z_{<6}, ρ_{<6})`, the factor every term shares. -/
def laneV : F.E := eqP (zv.take 6) (ρ.take 6)

/-- A segment's factor `eq(z_{≥ vars}, sel)`. -/
def fv (seg : TSeg) : F.E := eqKj seg.sel (zv.drop seg.vars) 0

/-- A piece's axes with their covers. -/
def axesOf (seg : TSeg) (p : Piece) : List (Nat × Cover) := (seg.parts.getD p.part []).zip p.covers

/-- What the program adds for piece `p` of `seg`, without the segment's factor. -/
def pieceV (seg : TSeg) (p : Piece) : F.E :=
  loopVal (zv.take seg.vars) 6 (axesOf seg p) * laneV zv ρ *
    eqP (loopPt (zv.take seg.vars) 6 (axesOf seg p)) (ρ.drop 6) * selVal ρ p

def segV (seg : TSeg) : F.E := sumL (seg.pieces.map fun p => fv zv seg * pieceV zv ρ seg p)

/-- The value `tilingWeight` computes. -/
def twVal (tiling : Option (List TSeg)) : F.E :=
  match tiling with
  | none => eqP zv ρ
  | some segs => sumL (segs.map (segV zv ρ))

end Values

/-- **`tilingWeight`** stands for `twVal`: from a claim point standing for `zv`,
the batch point's registers holding `ρ` and the selectors' registers. -/
theorem tilingWeightSteps_spec {s : St F} (h : Inv S s) (tiling : Option (List TSeg)) {sels : List (List V)}
    {z : List Co} {zv : List F.E} {r : List V} {ρ : List F.E} (hz : All₂ (CoHolds S s) z zv)
    (hr : HoldsL S s r ρ) (hsel : Sels S (tiling.getD []) ρ sels s) :
    CoSpec S s (tilingWeightSteps tiling sels z r) (twVal zv ρ tiling) := by
  cases tiling with
  | none =>
    unfold tilingWeightSteps
    dsimp only
    refine (eqP_foldlM _ ?_ z zv r ρ (Co.bit true) 1 s h hz hr rfl).conseq Iff.rfl ?_
    · intro c ri w x ρ0 a s1 h1 hc hri hw
      exact eqStep_spec h1 hc hri hw
    · rintro q s1 _ ⟨hq, hc1, he1⟩
      exact ⟨by rw [show (1 : F.E) * eqP zv ρ = eqP zv ρ by grind] at hq; exact hq, hc1, he1⟩
  | some segs =>
    unfold tilingWeightSteps
    dsimp only
    have hsel' : Sels S segs ρ sels s := hsel
    refine Spec.bindT (sum_loop (fun s' => All₂ (CoHolds S s') z zv ∧ HoldsL S s' r ρ)
      (fun _ _ _ hE hf => ⟨CoL.mono hE hf.1, HoldsL.mono hE hf.2⟩)
      (fun row (seg : TSeg) s' => All₂ (fun v (p : Piece) => Holds S s' v (selVal ρ p)) row seg.pieces)
      (fun _ _ _ _ _ hE h => h.imp fun _ _ hv => hv.mono hE) (laneV zv ρ) (segV zv ρ) _ ?outer segs sels none
      (Co.bit false) 0 s h ⟨hz, hr⟩ hsel' (fun _ h => nomatch h) rfl) ?fin
    case fin =>
      rintro q s1 hE ⟨-, hq, hc1, he1⟩
      refine Spec.pure hE.inv _ ⟨?_, hc1, he1⟩
      rw [show (0 : F.E) + sumL (segs.map (segV zv ρ)) = twVal zv ρ (some segs) by
        show _ = sumL (segs.map (segV zv ρ)); grind] at hq
      exact hq
    case outer =>
      intro seg row lane total t s1 h1 ⟨hz1, hr1⟩ hrow hl ht
      refine Spec.bindT (eqBits_spec h1 (show CoHolds S s1 (Co.bit true) 1 from rfl)
        (All₂.dropN seg.vars hz1) seg.sel) ?_
      rintro f s2 hE2 ⟨hf, hc2, he2⟩
      rw [show (1 : F.E) * eqKj seg.sel (zv.drop seg.vars) 0 = fv zv seg by
        show _ = eqKj seg.sel (zv.drop seg.vars) 0; grind] at hf
      split
      · have hf0 : fv zv seg = 0 := hf
        refine Spec.pure hE2.inv _ ⟨lane, total, rfl, hl.mono hE2, ?_, hc2, he2⟩
        rw [show t + segV zv ρ seg = t by
          unfold segV; rw [hf0, sumL_zero]; grind]
        exact ht.mono hE2
      · refine Spec.bindT (sum_loop (fun s' => All₂ (CoHolds S s') z zv ∧ HoldsL S s' r ρ ∧ CoHolds S s' f (fv zv seg))
          (fun _ _ _ hE hf => ⟨CoL.mono hE hf.1, HoldsL.mono hE hf.2.1, hf.2.2.mono hE⟩)
          (fun v (p : Piece) s' => Holds S s' v (selVal ρ p)) (fun _ _ _ _ _ hE h => h.mono hE) (laneV zv ρ)
          (fun p => fv zv seg * pieceV zv ρ seg p) _ ?inner seg.pieces row lane total t s2 hE2.inv
          ⟨CoL.mono hE2 hz1, HoldsL.mono hE2 hr1, hf⟩ (hrow.imp fun _ _ hv => hv.mono hE2) (hl.mono hE2)
          (ht.mono hE2)) ?_
        case inner =>
          intro p psel lane total t s3 h3 ⟨hz3, hr3, hf3⟩ hps hl3 ht3
          refine Spec.bindT (pieceWeight_spec h3 hf3 (seg.parts.getD p.part []) p (All₂.takeN seg.vars hz3)) ?_
          rintro ⟨c, pt⟩ s4 hE4 ⟨hc, hpt, hc4, he4⟩
          dsimp only at hc hpt ⊢
          have hptv := loopPt_holds (All₂.takeN seg.vars (CoL.mono hE4 hz3)) 6 ((seg.parts.getD p.part []).zip p.covers)
          rw [← hpt] at hptv
          have hval : t + fv zv seg * pieceV zv ρ seg p = t + fv zv seg *
              loopVal (zv.take seg.vars) 6 ((seg.parts.getD p.part []).zip p.covers) * laneV zv ρ *
              eqP (loopPt (zv.take seg.vars) 6 ((seg.parts.getD p.part []).zip p.covers)) (ρ.drop 6) * selVal ρ p := by
            unfold pieceV axesOf; grind
          split
          · have hc0 : fv zv seg * loopVal (zv.take seg.vars) 6 ((seg.parts.getD p.part []).zip p.covers) = 0 := hc
            refine Spec.pure hE4.inv _ ⟨lane, total, rfl, hl3.mono hE4, ?_, hc4, he4⟩
            rw [hval, hc0, show ∀ a b c : F.E, t + 0 * a * b * c = t from fun _ _ _ => by grind]
            exact ht3.mono hE4
          · have jp : ∀ (l : Co) (s5 : St F), Inv S s5 → Ext S s4 s5 True → Same s3 s5 →
                CoHolds S s5 l (laneV zv ρ) →
                Spec S s5 (do
                  let w ← c.mul l
                  let w2 ← forIn (pt.zip (List.drop 6 r)) w fun x w => do
                    let d ← x.1.eqV x.2
                    let w' ← w.mul d
                    pure (ForInStep.yield w')
                  let d ← w2.mul (Co.val psel)
                  let total' ← total.add d
                  pure (ForInStep.yield (some l, total'))) True
                (fun q s' => ∃ lane' total', q = .yield (lane', total') ∧ LaneOk S (laneV zv ρ) lane' s' ∧
                  CoHolds S s' total' (t + fv zv seg * pieceV zv ρ seg p) ∧ Same s3 s') := by
              intro l s5 h5 hE5 hs5 hl5
              refine Spec.bindT (coMul_spec h5 (hc.mono hE5) hl5) ?_
              rintro w s6 hE6 ⟨hw, hc6, he6⟩
              refine Spec.bindT (eqP_loop _ ?eqb pt _ (r.drop 6) (ρ.drop 6) w _ s6 hE6.inv
                (CoL.mono hE6 (CoL.mono hE5 hptv)) (All₂.dropN 6 (HoldsL.mono hE6 (HoldsL.mono hE5
                  (HoldsL.mono hE4 hr3)))) hw) ?_
              case eqb =>
                intro c' ri w' x ρ0 a s7 h7 hc' hri hw'
                refine Spec.bindT (coEqV_spec h7 hc' hri) ?_
                rintro d s8 hE8 ⟨hd, hc8, he8⟩
                refine Spec.bindT (coMul_spec hE8.inv (hw'.mono hE8) hd) ?_
                rintro m s9 hE9 ⟨hm, hc9, he9⟩
                exact Spec.pure hE9.inv _ ⟨m, rfl, hm, hc9.trans hc8, he9.trans he8⟩
              rintro w2 s7 hE7 ⟨hw2, hc7, he7⟩
              refine Spec.bindT (coMul_spec hE7.inv hw2
                (show CoHolds S s7 (Co.val psel) (selVal ρ p) from
                  ((((hps.mono hE4).mono hE5).mono hE6).mono hE7))) ?_
              rintro d s8 hE8 ⟨hd, hc8, he8⟩
              refine Spec.bindT (coAdd_spec hE8.inv ((((ht3.mono hE4).mono hE5).mono hE6 |>.mono hE7).mono hE8) hd) ?_
              rintro tt s9 hE9 ⟨htt, hc9, he9⟩
              refine Spec.pure hE9.inv _ ⟨some l, tt, rfl, fun l' hl' => ?_, ?_, ?_, ?_⟩
              · cases hl'; exact ((((hl5.mono hE6).mono hE7).mono hE8).mono hE9)
              · rw [hval]; exact htt
              · rw [hc9, hc8, hc7, hc6, hs5.1]
              · rw [he9, he8, he7, he6, hs5.2]
            cases lane with
            | some l =>
              refine Spec.bindT (Spec.pure hE4.inv l (Q := fun a s' => a = l ∧ s' = s4) ⟨rfl, rfl⟩) ?_
              rintro l' s5 _ ⟨rfl, hs⟩
              rw [hs]
              exact jp l' s4 hE4.inv (Ext.refl hE4.inv) ⟨hc4, he4⟩ ((hl3 l' rfl).mono hE4)
            | none =>
              refine Spec.bindT (eqP_foldlM _ ?lg (z.take 6) (zv.take 6) (r.take 6) (ρ.take 6) (Co.bit true) 1 s4
                hE4.inv (All₂.takeN 6 (CoL.mono hE4 hz3)) (All₂.takeN 6 (HoldsL.mono hE4 hr3)) rfl) ?_
              case lg =>
                intro c' ri w x ρ0 a s5 h5 hc' hri hw
                exact eqStep_spec h5 hc' hri hw
              rintro l s5 hE5 ⟨hl, hc5, he5⟩
              rw [show (1 : F.E) * eqP (zv.take 6) (ρ.take 6) = laneV zv ρ by
                show _ = eqP (zv.take 6) (ρ.take 6); grind] at hl
              exact jp l s5 hE5.inv hE5 ⟨hc5.trans hc4, he5.trans he4⟩ hl
        rintro q s3 hE3 ⟨hq1, hq2, hc3, he3⟩
        exact Spec.pure hE3.inv _ ⟨q.1, q.2, rfl, hq1, by unfold segV; exact hq2, hc3.trans hc2, he3.trans he2⟩

theorem tilingWeight_spec {s : St F} (h : Inv S s) (tiling : Option (List TSeg)) {sels : List (List V)}
    {z : List Co} {zv : List F.E} {r : List V} {ρ : List F.E} (hz : All₂ (CoHolds S s) z zv)
    (hr : HoldsL S s r ρ) (hsel : Sels S (tiling.getD []) ρ sels s) :
    CoSpec S s (tilingWeight tiling sels z r) (twVal zv ρ tiling) :=
  marked_spec _ _ _ _ (tilingWeightSteps_spec h tiling hz hr hsel) fun _ _ _ h => h

/-! ## The layout the parameters spell, and its weight -/

/-- A piece placed in the committed table: its axes above the word with their covers, and its selector. -/
def convPlaced (seg : TSeg) (p : Piece) : Dsig.Verifier.ClaimBatchSpec.Placed := ⟨convL (axesOf seg p), p.sel⟩

/-- A segment of the logical table: its first bit is its index times its size. -/
def convSeg (seg : TSeg) : Dsig.Verifier.ClaimBatchSpec.Seg := ⟨seg.sel * 2 ^ seg.vars, seg.vars, seg.pieces.map (convPlaced seg)⟩

/-- **The layout the closing parameters spell**, as `ClaimBatchSpec` reads a
`dsig_slab::layout::Layout`. -/
def layout (C : Closing) : Dsig.Verifier.ClaimBatchSpec.Shape :=
  ⟨C.claimVars, C.committedVars, C.tiling.isSome, (C.tiling.getD []).map convSeg⟩

theorem eqP_eqPt : ∀ (z ρ : List F.E), eqP z ρ = ClaimBatch.eqPt z ρ
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: z, r :: ρ => by
    show (1 + x + r) * eqP z ρ = ((1 - x) * (1 - r) + x * r) * ClaimBatch.eqPt z ρ
    rw [eqP_eqPt z ρ]; grind

theorem eqP_nil_right : ∀ (u : List F.E), eqP u [] = 1
  | [] => rfl
  | _ :: _ => rfl

theorem eqP_append : ∀ (u v ρ : List F.E), eqP (u ++ v) ρ = eqP u ρ * eqP v (ρ.drop u.length)
  | [], v, ρ => by
    rw [List.nil_append, List.length_nil, List.drop_zero]; show _ = 1 * _; grind
  | x :: u, v, [] => by
    simp only [List.drop_nil, eqP_nil_right]; grind
  | x :: u, v, r :: ρ => by
    show (1 + x + r) * eqP (u ++ v) ρ = ((1 + x + r) * eqP u ρ) * eqP v ((r :: ρ).drop (u.length + 1))
    rw [List.drop_succ_cons, eqP_append u v ρ]; grind

theorem eqP_take : ∀ (u ρ : List F.E) (n : Nat), u.length ≤ n → eqP u (ρ.take n) = eqP u ρ
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by rw [List.take_nil]
  | _ :: _, _ :: _, 0, h => by simp at h
  | x :: u, r :: ρ, n + 1, h => by
    rw [List.take_succ_cons]
    show (1 + x + r) * eqP u (ρ.take n) = (1 + x + r) * eqP u ρ
    rw [eqP_take u ρ n (by simp at h; omega)]

/-- A selector's bits against the point: `eq(bits(k), ρ) = eqKj k ρ`. -/
theorem eqP_lsbBits (k : Nat) : ∀ (ρ : List F.E) (j : Nat),
    eqP ((lsbBits ρ.length (k / 2 ^ j)).map Dsig.Category.bit) ρ = eqKj k ρ j
  | [], _ => rfl
  | r :: ρ, j => by
    have hd : k / 2 ^ j / 2 = k / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [List.length_cons, lsbBits, List.map_cons, hd]
    show (1 + Dsig.Category.bit (decide (k / 2 ^ j % 2 = 1)) + r) * eqP _ ρ = _
    rw [eqP_lsbBits k ρ (j + 1), eqKj, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h1 : k / 2 ^ j % 2 = 1
    · simp only [h1, decide_true, ↓reduceIte]
      show (1 + 1 + r) * _ = r * _; grind
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      show (1 + 0 + r) * _ = (1 + r) * _; grind

theorem termsPt_append (ρ : List F.E) : ∀ (a b : List (F.E × ClaimBatch.Weight F.E)),
    ClaimBatch.termsPt (a ++ b) ρ = ClaimBatch.termsPt a ρ + ClaimBatch.termsPt b ρ
  | [], b => by show _ = 0 + _; grind
  | (c, w) :: a, b => by
    show c * ClaimBatch.weightPt w ρ + ClaimBatch.termsPt (a ++ b) ρ =
      (c * ClaimBatch.weightPt w ρ + ClaimBatch.termsPt a ρ) + _
    rw [termsPt_append ρ a b]; grind

theorem termsPt_map {α : Type} (ρ : List F.E) (g : α → F.E × ClaimBatch.Weight F.E) :
    ∀ (l : List α), ClaimBatch.termsPt (l.map g) ρ = sumL (l.map fun x => (g x).1 * ClaimBatch.weightPt (g x).2 ρ)
  | [] => rfl
  | x :: l => by
    show (g x).1 * ClaimBatch.weightPt (g x).2 ρ + ClaimBatch.termsPt (l.map g) ρ = _ + sumL _
    rw [termsPt_map ρ g l]

theorem termsPt_flatMap {α : Type} (ρ : List F.E) (g : α → List (F.E × ClaimBatch.Weight F.E)) :
    ∀ (l : List α), ClaimBatch.termsPt (l.flatMap g) ρ = sumL (l.map fun x => ClaimBatch.termsPt (g x) ρ)
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, termsPt_append, termsPt_flatMap ρ g l]; rfl

/-- What `Closing.ok` requires of a piece of `seg`, in a committed table of `nc` variables. -/
def PieceOk (nc : Nat) (seg : TSeg) (p : Piece) : Prop :=
  6 + (seg.parts.getD p.part []).sum = seg.vars ∧ (seg.parts.getD p.part []).length = p.covers.length ∧
    p.vars = 6 + (p.covers.map Cover.free).sum ∧ p.vars ≤ nc ∧ ∀ ac ∈ axesOf seg p, AxisOk ac

/-- What `Closing.ok` requires of a segment, for claims of `cw` variables. -/
def SegOk (cw nc : Nat) (seg : TSeg) : Prop :=
  6 ≤ seg.vars ∧ seg.vars ≤ cw ∧ seg.sel < 2 ^ (cw - seg.vars) ∧ ∀ p ∈ seg.pieces, PieceOk nc seg p

theorem ok_claimVars {C : Closing} (hok : C.ok = true) : 6 ≤ C.claimVars := by
  simp only [Closing.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.2

theorem ok_untiled {C : Closing} (hok : C.ok = true) (ht : C.tiling = none) : C.claimVars = C.committedVars := by
  simp only [Closing.ok, ht, Bool.and_eq_true, beq_iff_eq] at hok
  exact hok.2

theorem ok_segs {C : Closing} (hok : C.ok = true) {segs : List TSeg} (ht : C.tiling = some segs) :
    ∀ seg ∈ segs, SegOk C.claimVars C.committedVars seg := by
  simp only [Closing.ok, ht, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  intro seg hseg
  obtain ⟨⟨⟨⟨h6, hv⟩, hsel⟩, hparts⟩, hpieces⟩ := hok.2 seg hseg
  refine ⟨h6, hv, hsel, fun p hp => ?_⟩
  obtain ⟨⟨⟨hp6, hpn⟩, hpv⟩, hm⟩ := hpieces p hp
  cases hax : seg.parts[p.part]? with
  | none => simp [hax] at hm
  | some axes =>
    simp only [hax, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
    have hg : seg.parts.getD p.part [] = axes := by simp [List.getD_eq_getElem?_getD, hax]
    have hmem : axes ∈ seg.parts := List.mem_of_getElem? hax
    refine ⟨by rw [hg]; exact hparts axes hmem, by rw [hg]; exact hm.1, hpv, hpn, fun ac hac => ?_⟩
    have hac' : ac ∈ axes.zip p.covers := by rw [← hg]; exact hac
    have := hm.2 ac hac'
    obtain ⟨a, cov⟩ := ac
    cases cov with
    | block f off =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this
    | «repeat» _ => trivial

/-- The free variables of the converted covers. -/
theorem freeVars_convL : ∀ (L : List (Nat × Cover)),
    Dsig.Verifier.ClaimBatchSpec.freeVars (convL L) = (L.map fun ac => ac.2.free).sum
  | [] => rfl
  | (a, .block f off) :: L => by
    show f + Dsig.Verifier.ClaimBatchSpec.freeVars (convL L) = _
    rw [freeVars_convL L]; simp [Cover.free]
  | (a, .repeat live) :: L => by
    show Dsig.Verifier.ClaimBatchSpec.freeVars (convL L) = _
    rw [freeVars_convL L]; simp [Cover.free]

theorem loopPt_length (zv : List F.E) : ∀ (L : List (Nat × Cover)) (pos : Nat), (∀ ac ∈ L, AxisOk ac) →
    pos + (L.map (·.1)).sum ≤ zv.length → (loopPt zv pos L).length = (L.map fun ac => ac.2.free).sum
  | [], _, _, _ => rfl
  | (a, cov) :: L, pos, hok, hlen => by
    have hl : pos + a + (L.map (·.1)).sum ≤ zv.length := by simp at hlen; omega
    have ih := loopPt_length zv L (pos + a) (fun ac h => hok ac (List.mem_cons_of_mem _ h)) hl
    have ha := hok (a, cov) (List.mem_cons_self ..)
    rw [show loopPt zv pos ((a, cov) :: L) = coverPt zv pos a cov ++ loopPt zv (pos + a) L from rfl,
      List.length_append, ih, List.map_cons, List.sum_cons]
    congr 1
    cases cov with
    | block f off =>
      obtain ⟨hf, -⟩ := ha
      simp only [coverPt, List.length_take, List.length_drop, Cover.free]
      have : min f (min a (zv.length - pos)) = f := by simp at hlen; omega
      rw [this]
    | «repeat» _ => rfl

/-- **One segment's terms are what the program adds for it.** -/
theorem seg_terms (cw nc : Nat) (zv ρ : List F.E) (hzv : zv.length = cw) (hρ : ρ.length = nc)
    (seg : TSeg) (hseg : SegOk cw nc seg) :
    ClaimBatch.termsPt ((convSeg seg).terms nc zv) ρ = segV zv ρ seg := by
  obtain ⟨h6, hv, hsel, hps⟩ := hseg
  unfold Dsig.Verifier.ClaimBatchSpec.Seg.terms Tiling.tiledTerms Dsig.Verifier.ClaimBatchSpec.Seg.tiles
  rw [show (convSeg seg).pieces = seg.pieces.map (convPlaced seg) from rfl]
  simp only [List.map_map]
  rw [termsPt_map]
  unfold segV
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨hsum, hlen, hpv, hpn, hax⟩ := hps p hp
  have hselc : (convSeg seg).sel = seg.sel := Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  have hzl : (zv.take seg.vars).length = seg.vars := by simp [hzv]; omega
  have hLsum : ((axesOf seg p).map (·.1)).sum = (seg.parts.getD p.part []).sum := by
    unfold axesOf; rw [List.map_fst_zip (by omega)]
  have hLfree : ((axesOf seg p).map fun ac => ac.2.free).sum = (p.covers.map Cover.free).sum := by
    unfold axesOf
    rw [show ((seg.parts.getD p.part []).zip p.covers).map (fun ac => ac.2.free) =
      (((seg.parts.getD p.part []).zip p.covers).map Prod.snd).map Cover.free by rw [List.map_map]; rfl,
      List.map_snd_zip (by omega)]
  have hcov : 6 + ((axesOf seg p).map (·.1)).sum ≤ (zv.take seg.vars).length := by rw [hLsum, hzl]; omega
  obtain ⟨hpw, hpp⟩ := loop_model (zv.take seg.vars) (axesOf seg p) 6 hax hcov
  have hptl : (loopPt (zv.take seg.vars) 6 (axesOf seg p)).length = (p.covers.map Cover.free).sum := by
    rw [loopPt_length _ _ 6 hax hcov, hLfree]
  have hfv : Tiling.eqAt (zv.drop seg.vars) seg.sel = fv zv seg := by
    have := eqKj_eqAt seg.sel (zv.drop seg.vars) 0 (by simp [hzv]; exact hsel)
    rw [Nat.pow_zero, Nat.div_one] at this
    exact this.symm
  have hdrop6 : ((zv.take seg.vars).take 6).drop 6 = [] := List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
  have htake6 : (zv.take seg.vars).take 6 = zv.take 6 := by rw [List.take_take, Nat.min_eq_left h6]
  have hpv' : Dsig.Verifier.ClaimBatchSpec.Placed.vars (convPlaced seg p) = p.vars := by
    show 6 + Dsig.Verifier.ClaimBatchSpec.freeVars (convL (axesOf seg p)) = p.vars
    rw [freeVars_convL, hLfree, hpv]
  have hsb := eqP_lsbBits p.sel (ρ.drop p.vars) 0
  rw [Nat.pow_zero, Nat.div_one, List.length_drop, hρ] at hsb
  show Dsig.Piop.CommRingOps.mul (Tiling.eqAt (zv.drop seg.vars) (convSeg seg).sel)
      (Tiling.pieceWeight (Dsig.Verifier.ClaimBatchSpec.wordAxis :: convL (axesOf seg p)) (zv.take seg.vars)) *
    ClaimBatch.weightPt (ClaimBatch.eqPairs (Tiling.piecePoint (Dsig.Verifier.ClaimBatchSpec.wordAxis ::
      convL (axesOf seg p)) (zv.take seg.vars) ++ (lsbBits (nc - Dsig.Verifier.ClaimBatchSpec.Placed.vars
        (convPlaced seg p)) p.sel).map Dsig.Category.bit)) ρ = fv zv seg * pieceV zv ρ seg p
  rw [ClaimBatch.weightPt_eqPairs, ← eqP_eqPt, hselc, hfv, hpv']
  show fv zv seg * (Tiling.eqAt (((zv.take seg.vars).take 6).drop 6) 0 *
      Tiling.pieceWeight (convL (axesOf seg p)) ((zv.take seg.vars).drop 6)) *
    eqP ((((zv.take seg.vars).take 6).take 6 ++ Tiling.piecePoint (convL (axesOf seg p)) ((zv.take seg.vars).drop 6)) ++
      (lsbBits (nc - p.vars) p.sel).map Dsig.Category.bit) ρ = _
  rw [hdrop6, ← hpw, ← hpp, htake6, List.take_take, Nat.min_self, eqP_append, eqP_append, List.length_append,
    hptl, List.length_take, hzv, Nat.min_eq_left (Nat.le_trans h6 hv), ← hpv, hsb, ← eqP_take (zv.take 6) ρ 6 (by simp only [List.length_take]; omega)]
  unfold pieceV selVal laneV
  show fv zv seg * (1 * _) * _ = _
  grind

/-- **The program's weight is the layout's**: for parameters `Closing.ok`
accepts, a claim point of `claimVars` values and a batch point of
`committedVars`, `twVal` is `Shape.weight` of `layout C`. -/
theorem twVal_eq (C : Closing) (hok : C.ok = true) (zv ρ : List F.E) (hzv : zv.length = C.claimVars)
    (hρ : ρ.length = C.committedVars) : twVal zv ρ C.tiling = (layout C).weight zv ρ := by
  unfold Dsig.Verifier.ClaimBatchSpec.Shape.weight Dsig.Verifier.ClaimBatchSpec.Shape.terms
  cases ht : C.tiling with
  | none =>
    have hti : (layout C).tiled = false := by simp [layout, ht]
    rw [hti]
    show eqP zv ρ = 1 * ClaimBatch.weightPt (ClaimBatch.eqPairs zv) ρ + 0
    rw [ClaimBatch.weightPt_eqPairs, ← eqP_eqPt]; grind
  | some segs =>
    have hti : (layout C).tiled = true := by simp [layout, ht]
    rw [hti]
    simp only [↓reduceIte]
    rw [show (layout C).segs = segs.map convSeg by simp [layout, ht], termsPt_flatMap, List.map_map]
    show sumL (segs.map (segV zv ρ)) = _
    congr 1
    refine List.map_congr_left fun seg hseg => ?_
    exact (seg_terms C.claimVars C.committedVars zv ρ hzv hρ seg (ok_segs hok ht seg hseg)).symm

/-- **`pieceSelectors` and `tilingWeight` compute the layout's tiling weight**:
`TransparentClosingSpec.TilingSpec` for `Shape.weight` of `layout C`, for
parameters `Closing.ok` accepts (which `TransparentClosing.parse` requires
before the emitter builds the step). -/
def closingTiling (S : Streams) (C : Closing) (hok : C.ok = true) :
    TilingSpec (F := F) S C (fun z ρ => (layout C).weight z ρ) where
  Sel ρ sels s := Sels S (C.tiling.getD []) ρ sels s
  mono _ _ _ _ _ hE h := Sels.mono hE h
  sel _ _ _ h hp _ := pieceSelectors_spec h _ hp
  weight _ _ _ ρ _ zv h hs hp hρ hz hzv := by
    have := tilingWeight_spec h C.tiling hz hp hs
    rw [twVal_eq C hok zv ρ hzv hρ] at this
    exact this

theorem ok_claims {C : Closing} (hok : C.ok = true) : 2 ≤ C.claims.length := by
  simp only [Closing.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.1.1

theorem pieceWF_convL : ∀ (L : List (Nat × Cover)), (∀ ac ∈ L, AxisOk ac) → Tiling.Piece.WF (convL L)
  | [], _ => trivial
  | (a, .block f off) :: L, h => ⟨(h (a, .block f off) (List.mem_cons_self ..)).1,
      pieceWF_convL L fun ac hac => h ac (List.mem_cons_of_mem _ hac)⟩
  | (_, .repeat _) :: L, h => pieceWF_convL L fun ac hac => h ac (List.mem_cons_of_mem _ hac)

theorem pieceVars_convL (L : List (Nat × Cover)) : Tiling.Piece.vars (convL L) = (L.map (·.1)).sum := by
  unfold Tiling.Piece.vars convL
  rw [List.map_map, ← List.sum_eq_foldr]
  rfl

/-- **The layout is well formed** (`ClaimBatchSpec.Shape.WF`, a hypothesis of
`shape_claim_batch_sound`) for parameters `Closing.ok` accepts. -/
theorem layout_wf (C : Closing) (hok : C.ok = true) : (layout C).WF := by
  refine ⟨fun hti => ?_, fun s hs => ?_⟩
  · have ht : C.tiling = none := by
      cases h : C.tiling with
      | none => rfl
      | some _ => simp [layout, h] at hti
    exact (ok_untiled hok ht).symm
  · cases ht : C.tiling with
    | none => simp [layout, ht] at hs
    | some segs =>
      simp only [layout, ht, Option.getD_some, List.mem_map] at hs
      obtain ⟨seg, hseg, rfl⟩ := hs
      obtain ⟨h6, hv, -, hps⟩ := ok_segs hok ht seg hseg
      refine ⟨h6, hv, fun pl hpl => ?_⟩
      simp only [convSeg, List.mem_map] at hpl
      obtain ⟨p, hp, rfl⟩ := hpl
      obtain ⟨hsum, hlen, hpv, hpn, hax⟩ := hps p hp
      have hLsum : ((axesOf seg p).map (·.1)).sum = (seg.parts.getD p.part []).sum := by
        unfold axesOf; rw [List.map_fst_zip (by omega)]
      have hLfree : ((axesOf seg p).map fun ac => ac.2.free).sum = (p.covers.map Cover.free).sum := by
        unfold axesOf
        rw [show ((seg.parts.getD p.part []).zip p.covers).map (fun ac => ac.2.free) =
          (((seg.parts.getD p.part []).zip p.covers).map Prod.snd).map Cover.free by rw [List.map_map]; rfl,
          List.map_snd_zip (by omega)]
      refine ⟨pieceWF_convL _ hax, ?_, ?_⟩
      · show 6 + Tiling.Piece.vars (convL (axesOf seg p)) = seg.vars
        rw [pieceVars_convL, hLsum, hsum]
      · show 6 + Dsig.Verifier.ClaimBatchSpec.freeVars (convL (axesOf seg p)) ≤ C.committedVars
        rw [freeVars_convL, hLfree, ← hpv]; exact hpn

#assert_std_axioms coMul_spec coAdd_spec coEqV_spec eqBits_spec eqKj_eqAt prefixEq_spec selector_spec
  pieceSelectors_spec eqP_loop eqP_foldlM pieceWeight_spec loop_model tilingWeight_spec seg_terms twVal_eq
  layout_wf

end PanZk.Zkvm.TransparentClosingTiling
