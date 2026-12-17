import Dsig.Verifier.ClaimBatchC
import Dsig.Verifier.ClaimBatchSpec
import Dsig.Verifier.WiringCSound

/-! # The compiled claim-batch weight is the specification's

`Dsig.Verifier.ClaimBatchC` is the scalar code `dsig-slab` links; its operations act on handles.
Here they act on a field `F` itself (`Model`, as in `Dsig.Verifier.WiringCSound`): the field
operations, a zero test that answers true only for zero (`Env.isZ`, so every theorem holds for
the Rust's `cb_is_zero` and for the recording instance's constant `false`), the coordinates of
a point, `eq` as `eqVec` of the coordinates it names, the words of the layout. That the Rust operations compute these
(products and sums of `GF(2^320)`, tables of `eq`) is outside the proof, as in `WiringCSound`.

* `decode`: the layout's words as a `ClaimBatchSpec.Shape`, read where the code reads them.
* `wordsOk_facts`, `facts_wf`: words the code accepts (`wordsOk`, which it checks itself as
  `cb_words_ok`) decode to a well-formed shape, so `ClaimBatchSpec.mle_logical` and
  `ClaimBatchSpec.shape_claim_batch_sound` apply to them.
* `claimWeight_eq`: in characteristic two, for words the code accepts, the code's tiling weight
  of the claim at coordinate `zb` is `(decode w).weight z ρ`, `z` the `n` coordinates from `zb`
  and `ρ` the `nc` from `rb`.
* `batchWeight_eq`: its `Σ_i γ^i t_i` is `(decode w).batchWeight γ zs ρ` on the claim batch's
  point (the claims' points, then `γ`, then `ρ` from `rhoAt`); `batchWeight_eq_weightAt'`:
  that is `ClaimBatch.weightAt` of the claims' linear claims, the weight `claim_batch_sound`
  is about. `claimWeight_pushes`, `batchWeight_pushes`: what the exports push.

No hypothesis beyond `Char2 F` (true of `GF(2^320)`) and `wordsOk` (the code's own check). The
route: each loop of the code is a product or a sum over its range (`pairProd_eq`, `eqGo_eq`,
`prefixGo_eq`, `axesGo_eq`, `piecesGo_eq`, `segsGo_eq`, `batchGo_eq`); `axesVal` is a piece's
weight times its committed point's `eq` as the code computes it, axis by axis; `axesVal_eq` and
`piece_term` relate it to `Tiling.pieceWeight` and `Tiling.piecePoint`, and `weight_tiled`
factors the specification's weight the way the code sums it. -/

namespace Dsig.Verifier.ClaimBatchCSound

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit Ops
open Dsig.Verifier.ClaimBatchSpec
open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.Tiling
open CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Verifier.WiringCSound (Env Model vec vec_length vec_take vec_drop u_add u_sub u_mul u_ofNat u_shr)

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-! ## The model -/

noncomputable instance instModel (env : Env F) : ClaimBatchC.Ops (Model env) (List F) where
  mul a b := (mul a b : F)
  add a b := (add a b : F)
  zero := (zero : F)
  one := (one : F)
  coord i := env.x.getD i.toNat (zero : F)
  eq b n i := (eqVec (vec env.x b n) i.toNat : F)
  word := env.w
  push t h := t ++ [(h : F)]
  get t i := t.getD i.toNat (zero : F)
  len t := UInt64.ofNat t.length
  isZero v := env.isZ v

/-- Coordinate `i` of the model's point. -/
def cx (env : Env F) (i : UInt64) : F := env.x.getD i.toNat zero

section model

variable {env : Env F}

@[simp] theorem add_def (a b : Model env) : (ClaimBatchC.Ops.add a b : Model env) = (add (a : F) b : F) := rfl
@[simp] theorem mul_def (a b : Model env) : (ClaimBatchC.Ops.mul a b : Model env) = (mul (a : F) b : F) := rfl
@[simp] theorem zero_def : (ClaimBatchC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (ClaimBatchC.one : Model env) = (one : F) := rfl
@[simp] theorem coord_def (i : UInt64) : (ClaimBatchC.Ops.coord i : Model env) = cx env i := rfl
@[simp] theorem eq_def (b n i : UInt64) :
    (ClaimBatchC.Ops.eq b n i : Model env) = (eqVec (vec env.x b n) i.toNat : F) := rfl
@[simp] theorem word_def (i : UInt64) : ClaimBatchC.Ops.word (Model env) i = env.w i := rfl
@[simp] theorem push_def (t : List F) (h : Model env) : ClaimBatchC.Ops.push t h = t ++ [(h : F)] := rfl

/-- The zero test's contract: true only for zero (`Env.isZ_ok`). -/
theorem isZero_ok (a : Model env) (h : ClaimBatchC.Ops.isZero a = true) : (a : F) = zero := env.isZ_ok a h

@[simp] theorem eqBit_def (a : Model env) (b : Bool) :
    (ClaimBatchC.eqBit a b : Model env) = (if b then (a : F) else add one a) := by
  cases b <;> rfl

end model

/-! ## Products over a range -/

/-- `Π_{j ≤ u < j + m} f u`. -/
def prodR (f : Nat → F) : Nat → Nat → F
  | _, 0 => one
  | j, m + 1 => mul (f j) (prodR f (j + 1) m)

theorem prodR_congr (f g : Nat → F) : ∀ (j m : Nat), (∀ u, j ≤ u → u < j + m → f u = g u) →
    prodR f j m = prodR g j m
  | _, 0, _ => rfl
  | j, m + 1, h => by
    simp only [prodR]
    rw [h j (Nat.le_refl _) (by omega), prodR_congr f g (j + 1) m (fun u h1 h2 => h u (by omega) (by omega))]

/-- `eq` of two vectors, pair by pair. -/
theorem eqPt_range' (f g : Nat → F) : ∀ (j m : Nat),
    eqPt ((List.range' j m).map f) ((List.range' j m).map g)
      = prodR (fun u => add (mul (sub one (f u)) (sub one (g u))) (mul (f u) (g u))) j m
  | _, 0 => rfl
  | j, m + 1 => by
    simp only [List.range'_succ, List.map_cons, eqPt, prodR]
    rw [eqPt_range' f g (j + 1) m]

/-- `eqVec` of a vector at `k`, read from bit `j` of `k` on. -/
theorem eqVec_range' (f : Nat → F) (k : Nat) : ∀ (j m : Nat),
    eqVec ((List.range' j m).map f) (k / 2 ^ j)
      = prodR (fun u => if k.testBit u then f u else add one (f u)) j m
  | _, 0 => rfl
  | j, m + 1 => by
    simp only [List.range'_succ, List.map_cons, eqVec, prodR]
    have hd : k / 2 ^ j / 2 = k / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hb : (k / 2 ^ j % 2 = 1) = (k.testBit j = true) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp
    rw [hd, eqVec_range' f k (j + 1) m]
    simp only [hb]

theorem vec_range' (x : List F) (b n : UInt64) :
    vec x b n = (List.range' 0 n.toNat).map fun u => x.getD (b + UInt64.ofNat u).toNat zero := by
  simp [vec, List.range_eq_range']


/-! ## The layout's words, read where the code reads them -/

/-- The first axis record. -/
def oAw (w : UInt64 → UInt64) : UInt64 := 6 + 4 * w 3 + 3 * w 4

/-- The first piece record. -/
def oPw (w : UInt64 → UInt64) : UInt64 := 6 + 4 * w 3

/-- Axis `a`: its variables and cover. -/
def axisAt (w : UInt64 → UInt64) (a : UInt64) : Nat × Cover :=
  ((w (oAw w + 4 * a)).toNat,
    if w (oAw w + 4 * a + 1) = 0 then .block (w (oAw w + 4 * a + 2)).toNat (w (oAw w + 4 * a + 3)).toNat
    else .rep (w (oAw w + 4 * a + 2)).toNat)

/-- The `m` axes from `k`. -/
def axesFrom (w : UInt64 → UInt64) (k m : Nat) : Piece := (List.range' k m).map fun a => axisAt w (UInt64.ofNat a)

/-- An axis the code evaluates exactly: at most 63 variables, a block freeing at most them. -/
def AxOk (a : Nat × Cover) : Prop := a.1 ≤ 63 ∧ ∀ f s, a.2 = .block f s → f ≤ a.1

/-- A piece's weight times its committed point's `eq` at `ρ`, axis by axis as the code computes
it: `z` the coordinates of its axes, `ρ` the committed coordinates from its first free one. -/
def axesVal (z ρ : List F) (sel : Nat) : Piece → F
  | [] => eqVec ρ sel
  | (v, .block f s) :: p =>
    mul (mul (eqAt ((z.take v).drop f) s) (eqPt ((z.take v).take f) (ρ.take f))) (axesVal (z.drop v) (ρ.drop f) sel p)
  | (v, .rep live) :: p => mul (sub one (prefixW (z.take v) live)) (axesVal (z.drop v) ρ sel p)

/-! ## The loops -/

section loops

variable {env : Env F}

theorem toNat_succ {j k : UInt64} (h : j < k) : (j + 1).toNat = j.toNat + 1 := by
  have h' : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hk : k.toNat < 2 ^ 64 := k.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem bit_testBit (x : UInt64) (u : Nat) (hu : u < 64) : ClaimBatchC.bit x (UInt64.ofNat u) = x.toNat.testBit u :=
  WiringCSound.bit_eq x u hu

theorem pairProd_eq (a b k : UInt64) (j : UInt64) (acc : Model env) (hj : j ≤ k) :
    (pairProd (H := Model env) a b k j acc : F) = mul acc (prodR (fun u => add (add one (cx env (a + UInt64.ofNat u)))
      (cx env (b + UInt64.ofNat u))) j.toNat (k.toNat - j.toNat)) := by
  induction j, acc using pairProd.induct (H := Model env) (a := a) (b := b) (k := k) with
  | case1 j acc h ih =>
    rw [pairProd, dite_eq_left_of_eq_true (eq_true h), ih (by have := toNat_succ h; exact UInt64.le_iff_toNat_le.2 (by
      have := UInt64.lt_iff_toNat_lt.1 h; omega))]
    have hm : k.toNat - j.toNat = (k.toNat - (j + 1).toNat) + 1 := by
      have := UInt64.lt_iff_toNat_lt.1 h; rw [toNat_succ h]; omega
    rw [hm, prodR, toNat_succ h, UInt64.ofNat_toNat]
    simp only [add_def, mul_def, one_def, coord_def]
    rw [mul_assoc]
  | case2 j acc h =>
    rw [pairProd, dite_eq_right_of_eq_false (eq_false h)]
    have : k.toNat - j.toNat = 0 := by
      have := UInt64.le_iff_toNat_le.1 hj; have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    rw [this, prodR, mul_one]

/-- `m` coordinates from `b` (positions wrap as `UInt64` does). -/
def vecN (x : List F) (b : UInt64) (m : Nat) : List F :=
  (List.range' 0 m).map fun u => x.getD (b + UInt64.ofNat u).toNat zero

theorem vec_vecN (x : List F) (b n : UInt64) : vec x b n = vecN x b n.toNat := by
  simp [vec, vecN, List.range_eq_range']

theorem vecN_length (x : List F) (b : UInt64) (m : Nat) : (vecN x b m).length = m := by simp [vecN]

theorem vecN_take (x : List F) (b : UInt64) (m k : Nat) (hk : k ≤ m) : (vecN x b m).take k = vecN x b k := by
  apply List.ext_getElem
  · simp [vecN_length, Nat.min_eq_left hk]
  · intro i h1 h2
    simp [vecN]

theorem vecN_drop (x : List F) (b : UInt64) (m k : Nat) :
    (vecN x b m).drop k = vecN x (b + UInt64.ofNat k) (m - k) := by
  apply List.ext_getElem
  · simp [vecN_length]
  · intro i h1 h2
    simp only [vecN, List.getElem_drop, List.getElem_map, List.getElem_range']
    congr 2
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    simp

theorem vecN_cons (x : List F) (b : UInt64) (m : Nat) :
    vecN x b (m + 1) = x.getD b.toNat zero :: vecN x (b + 1) m := by
  apply List.ext_getElem
  · simp [vecN_length]
  · intro i h1 h2
    cases i with
    | zero => simp [vecN]
    | succ i =>
      simp only [vecN, List.getElem_map, List.getElem_range', List.getElem_cons_succ]
      congr 2
      rw [UInt64.add_assoc, show 0 + 1 * (i + 1) = 1 + (0 + 1 * i) by omega, UInt64.ofNat_add]
      rfl

/-- `eq` of two vectors as `prodR` (characteristic two: `(1 - a)(1 - b) + a b = 1 + a + b`). -/
theorem eqPt_vecN (h2 : Char2 F) (x : List F) (a b : UInt64) (m : Nat) :
    eqPt (vecN x a m) (vecN x b m)
      = prodR (fun u => add (add one (x.getD (a + UInt64.ofNat u).toNat zero)) (x.getD (b + UInt64.ofNat u).toNat zero)) 0 m := by
  rw [vecN, vecN, eqPt_range']
  refine prodR_congr _ _ 0 m (fun u _ _ => ?_)
  simp only [sub_char2 h2]
  have h := add_self_char2 h2
  generalize x.getD (a + UInt64.ofNat u).toNat zero = p
  generalize x.getD (b + UInt64.ofNat u).toNat zero = q
  -- (1 + p)(1 + q) + p q = 1 + p + q
  rw [right_distrib, left_distrib, left_distrib, one_mul, mul_one, one_mul]
  have hpq := h (mul p q)
  calc add (add (add one q) (add p (mul p q))) (mul p q)
      = add (add (add one p) q) (add (mul p q) (mul p q)) := by field_alg
    _ = add (add one p) q := by rw [hpq, add_zero]

theorem eqVec_vecN (x : List F) (b : UInt64) (m k : Nat) :
    eqVec (vecN x b m) k
      = prodR (fun u => if k.testBit u then x.getD (b + UInt64.ofNat u).toNat zero
          else add one (x.getD (b + UInt64.ofNat u).toNat zero)) 0 m := by
  have h := eqVec_range' (fun u => x.getD (b + UInt64.ofNat u).toNat zero) k 0 m
  simpa [vecN] using h

theorem eqGo_eq (b n k j : UInt64) (acc : Model env) (hj : j ≤ n) (hn : n.toNat ≤ 64) :
    (eqGo (H := Model env) b n k j acc : F) = mul acc (prodR (fun u => if k.toNat.testBit u then
      cx env (b + UInt64.ofNat u) else add one (cx env (b + UInt64.ofNat u))) j.toNat (n.toNat - j.toNat)) := by
  induction j, acc using eqGo.induct (H := Model env) (b := b) (n := n) (k := k) with
  | case1 j acc h hz =>
    rw [eqGo, dite_eq_left_of_eq_true (eq_true h)]
    simp only [hz, ↓reduceIte]
    rw [isZero_ok acc hz, zero_mul]
  | case2 j acc h hz ih =>
    have hjn := UInt64.lt_iff_toNat_lt.1 h
    rw [eqGo, dite_eq_left_of_eq_true (eq_true h)]
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [ih (UInt64.le_iff_toNat_le.2 (by rw [toNat_succ h]; omega))]
    have hm : n.toNat - j.toNat = (n.toNat - (j + 1).toNat) + 1 := by rw [toNat_succ h]; omega
    rw [hm, prodR, toNat_succ h]
    have hb : ClaimBatchC.bit k j = k.toNat.testBit j.toNat := by
      rw [← bit_testBit k j.toNat (by omega), UInt64.ofNat_toNat]
    simp only [mul_def, eqBit_def, coord_def, hb, UInt64.ofNat_toNat]
    rw [mul_assoc]
  | case3 j acc h =>
    rw [eqGo, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat - j.toNat = 0 := by
      have := UInt64.le_iff_toNat_le.1 hj; have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    rw [this, prodR, mul_one]

/-- `Tiling.eqAt` is `eqVec` below `2 ^ |z|` and zero from it, in characteristic two. -/
theorem eqAt_eqVec (h2 : Char2 F) : ∀ (z : List F) (k : Nat),
    eqAt z k = if k < 2 ^ z.length then eqVec z k else zero
  | [], k => by
    show (if k = 0 then one else zero) = if k < 2 ^ 0 then (one : F) else zero
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Nat.lt_one_iff]
  | z₀ :: z, k => by
    rw [eqAt, eqAt_eqVec h2 z (k / 2)]
    simp only [List.length_cons, eqVec, sub_char2 h2]
    have hiff : k / 2 < 2 ^ z.length ↔ k < 2 ^ (z.length + 1) := by rw [Nat.pow_succ]; omega
    by_cases hk : k < 2 ^ (z.length + 1)
    · simp only [hk, hiff.2 hk, ↓reduceIte]
    · simp only [hk, mt hiff.1 hk, ↓reduceIte, mul_zero]

theorem eqAtC_eq (h2 : Char2 F) (b m k : UInt64) (hm : m.toNat < 64) :
    (eqAtC (H := Model env) b m k : F) = eqAt (vecN env.x b m.toNat) k.toNat := by
  rw [eqAt_eqVec h2, vecN_length, eqAtC]
  have hs : (k >>> m).toNat = k.toNat / 2 ^ m.toNat := u_shr k m hm
  by_cases hk : k.toNat < 2 ^ m.toNat
  · have h0 : (k >>> m != 0) = false := by
      have : k >>> m = 0 := by
        apply UInt64.toNat_inj.1; rw [hs]; simp [Nat.div_eq_of_lt hk]
      simp [this]
    simp only [h0, hk, Bool.false_eq_true, ↓reduceIte]
    rw [eqVec_vecN]
    rw [eqGo_eq b m k 0 _ (UInt64.le_iff_toNat_le.2 (by simp)) (by omega)]
    simp only [one_def, UInt64.toNat_zero, Nat.sub_zero, one_mul]
    rfl
  · have h0 : (k >>> m != 0) = true := by
      have : k >>> m ≠ 0 := by
        intro h; have := congrArg UInt64.toNat h; rw [hs] at this
        simp at this
        have := Nat.div_eq_zero_iff_lt (Nat.two_pow_pos m.toNat) |>.1 (by simpa using this)
        omega
      simpa using this
    simp only [h0, hk, ↓reduceIte]
    rfl

theorem pairProd_zero (h2 : Char2 F) (a b k : UInt64) (acc : Model env) :
    (pairProd (H := Model env) a b k 0 acc : F) = mul acc (eqPt (vecN env.x a k.toNat) (vecN env.x b k.toNat)) := by
  rw [pairProd_eq a b k 0 acc (UInt64.le_iff_toNat_le.2 (by simp)), eqPt_vecN h2]
  rfl

theorem toNat_pred {j : UInt64} (h : 0 < j) : (j - 1).toNat = j.toNat - 1 := by
  have := UInt64.lt_iff_toNat_lt.1 h
  rw [u_sub (by simp; omega)]; simp

theorem prefix_step (zb live v j : UInt64) (h0 : 0 < j) (hj : j ≤ v) (hv : v.toNat < 64) :
    j - 1 ≤ v ∧
      (vecN env.x zb v.toNat).drop (j - 1).toNat = cx env (zb + (j - 1)) :: (vecN env.x zb v.toNat).drop j.toNat ∧
      live.toNat / 2 ^ (j - 1).toNat / 2 = live.toNat / 2 ^ j.toNat ∧
      ((live.toNat / 2 ^ (j - 1).toNat % 2 = 1) ↔ ClaimBatchC.bit live (j - 1) = true) := by
  have hj' := UInt64.le_iff_toNat_le.1 hj
  have hj0 := UInt64.lt_iff_toNat_lt.1 h0
  simp at hj0
  have hpj := toNat_pred h0
  have hlt : (j - 1).toNat < (vecN env.x zb v.toNat).length := by rw [vecN_length, hpj]; omega
  refine ⟨UInt64.le_iff_toNat_le.2 (by rw [hpj]; omega), ?_, ?_, ?_⟩
  · rw [List.drop_eq_getElem_cons hlt]
    congr 1
    · simp [vecN, cx]
    · congr 1; rw [hpj]; omega
  · rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, hpj]; congr 2; omega
  · have hb := bit_testBit live (j - 1).toNat (by rw [hpj]; omega)
    rw [UInt64.ofNat_toNat] at hb
    rw [hb, Nat.testBit_eq_decide_div_mod_eq]
    simp

theorem prefixGo_eq (h2 : Char2 F) (zb live v : UInt64) (hv : v.toNat < 64) (j : UInt64) (p e : Model env)
    (hj : j ≤ v)
    (hp : (p : F) = prefixW ((vecN env.x zb v.toNat).drop j.toNat) (live.toNat / 2 ^ j.toNat))
    (he : (e : F) = eqAt ((vecN env.x zb v.toNat).drop j.toNat) (live.toNat / 2 ^ j.toNat)) :
    (prefixGo (H := Model env) zb live j p e : F) = prefixW (vecN env.x zb v.toNat) live.toNat := by
  induction j, p, e using prefixGo.induct (H := Model env) (zb := zb) (live := live) with
  | case1 j p e h0 _z hb ih =>
    obtain ⟨hle, hdrop, hq, hc⟩ := prefix_step (env := env) zb live v j h0 hj hv
    have hc' := hc.2 hb
    rw [prefixGo, dite_eq_left_of_eq_true (eq_true h0)]
    simp only [hb, ↓reduceIte]
    rw [ih hle (by rw [hdrop, prefixW, hq]; simp only [hc', ↓reduceIte, _z, add_def, mul_def, one_def, coord_def,
        hp, he, sub_char2 h2])
      (by rw [hdrop, eqAt, hq]; simp only [hc', ↓reduceIte, _z, mul_def, coord_def, he])]
  | case2 j p e h0 _z hb ih =>
    obtain ⟨hle, hdrop, hq, hc⟩ := prefix_step (env := env) zb live v j h0 hj hv
    have hc' : ¬ (live.toNat / 2 ^ (j - 1).toNat % 2 = 1) := fun h => hb (hc.1 h)
    rw [prefixGo, dite_eq_left_of_eq_true (eq_true h0)]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [ih hle (by rw [hdrop, prefixW, hq]; simp only [hc', ↓reduceIte, hp])
      (by rw [hdrop, eqAt, hq]; simp only [hc', ↓reduceIte, _z, mul_def, add_def, one_def, coord_def, he,
        sub_char2 h2])]
  | case3 j p e h0 =>
    rw [prefixGo, dite_eq_right_of_eq_false (eq_false h0), hp]
    have : j.toNat = 0 := by have := mt UInt64.lt_iff_toNat_lt.2 h0; simp at this; omega
    simp [this]

theorem prefixAt_eq (h2 : Char2 F) (zb v live : UInt64) (hv : v.toNat < 64) :
    (prefixAt (H := Model env) zb v live : F) = prefixW (vecN env.x zb v.toNat) live.toNat := by
  have hs : (live >>> v).toNat = live.toNat / 2 ^ v.toNat := u_shr live v hv
  have hd : (vecN env.x zb v.toNat).drop v.toNat = [] := by
    apply List.drop_eq_nil_of_le; rw [vecN_length]; exact Nat.le_refl _
  unfold prefixAt
  by_cases h0 : live.toNat / 2 ^ v.toNat = 0
  · have : (live >>> v == 0) = true := by
      simp only [beq_iff_eq]; apply UInt64.toNat_inj.1; rw [hs, h0]; rfl
    simp only [this, ↓reduceIte]
    exact prefixGo_eq h2 zb live v hv v _ _ (UInt64.le_refl v) (by rw [hd, h0]; rfl) (by rw [hd, h0]; rfl)
  · have : ¬ (live >>> v == 0) = true := by
      simp only [beq_iff_eq]; intro h; apply h0; rw [← hs, h]; rfl
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact prefixGo_eq h2 zb live v hv v _ _ (UInt64.le_refl v)
      (by rw [hd]; simp only [prefixW, h0, ↓reduceIte]; rfl) (by rw [hd]; simp only [eqAt, h0, ↓reduceIte]; rfl)

theorem oA_model : oA (Model env) = oAw env.w := rfl

theorem axesFrom_succ (w : UInt64 → UInt64) (k m : Nat) :
    axesFrom w k (m + 1) = axisAt w (UInt64.ofNat k) :: axesFrom w (k + 1) m := rfl

/-- A step the code skips when `a` is zero: its result is the step's when that is zero too. -/
theorem ite_isZero (a : Model env) (x y : F) (h : (a : F) = zero → x = y) :
    (if ClaimBatchC.Ops.isZero a = true then x else y) = y := by
  by_cases hz : ClaimBatchC.Ops.isZero a = true
  · simp only [hz, ↓reduceIte]; exact h (isZero_ok a hz)
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem axes_head (k kEnd : UInt64) (h : k < kEnd) :
    axesFrom env.w k.toNat (kEnd.toNat - k.toNat)
      = axisAt env.w k :: axesFrom env.w (k + 1).toNat (kEnd.toNat - (k + 1).toNat) := by
  have hkl := UInt64.lt_iff_toNat_lt.1 h
  rw [toNat_succ h, show kEnd.toNat - k.toNat = (kEnd.toNat - (k.toNat + 1)) + 1 by omega, axesFrom_succ,
    UInt64.ofNat_toNat]

theorem axesGo_eq (h2 : Char2 F) (zb nc sel kEnd : UInt64) (k zpos rpos : UInt64) (acc : Model env)
    (hk : k ≤ kEnd)
    (hax : ∀ a ∈ axesFrom env.w k.toNat (kEnd.toNat - k.toNat), AxOk a)
    (hr : rpos.toNat + freeVars (axesFrom env.w k.toNat (kEnd.toNat - k.toNat)) ≤ nc.toNat) :
    (axesGo (H := Model env) zb nc sel kEnd k zpos rpos acc : F)
      = mul acc (axesVal (vecN env.x (zb + zpos) (Piece.vars (axesFrom env.w k.toNat (kEnd.toNat - k.toNat))))
          (vecN env.x rpos (nc.toNat - rpos.toNat)) sel.toNat (axesFrom env.w k.toNat (kEnd.toNat - k.toNat))) := by
  have hnc : nc.toNat < 2 ^ 64 := nc.toNat_lt
  generalize hm : kEnd.toNat - k.toNat = m at hax hr ⊢
  induction m generalizing k zpos rpos acc with
  | zero =>
    have h : ¬ k < kEnd := by
      intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [axesGo, dite_eq_right_of_eq_false (eq_false h)]
    simp only [axesFrom, List.range'_zero, List.map_nil, axesVal, mul_def, eq_def] at hr ⊢
    rw [vec_vecN, u_sub (by simp [freeVars] at hr; omega)]
  | succ m ih =>
    have h : k < kEnd := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hm' : kEnd.toNat - (k + 1).toNat = m := by rw [toNat_succ h]; omega
    have hk' : k + 1 ≤ kEnd := UInt64.le_iff_toNat_le.2 (by rw [toNat_succ h]; omega)
    have hhead : axesFrom env.w k.toNat (m + 1) = axisAt env.w k :: axesFrom env.w (k + 1).toNat m := by
      rw [← hm, axes_head k kEnd h, hm']
    rw [hhead] at hax hr ⊢
    rw [axesGo, dite_eq_left_of_eq_true (eq_true h)]
    simp only [rd, word_def, oA_model]
    have hax0 := hax _ (List.mem_cons_self ..)
    have haxr : ∀ a ∈ axesFrom env.w (k + 1).toNat m, AxOk a := fun a ha => hax a (List.mem_cons_of_mem _ ha)
    by_cases hw : env.w (oAw env.w + 4 * k + 1) = 0
    · have hA : axisAt env.w k = ((env.w (oAw env.w + 4 * k)).toNat, .block (env.w (oAw env.w + 4 * k + 2)).toNat (env.w (oAw env.w + 4 * k + 3)).toNat) := by
        simp only [axisAt, hw, ↓reduceIte]
      rw [hA] at hax0 hr ⊢
      obtain ⟨hv63, hxv⟩ := hax0
      have hxv' := hxv _ _ rfl
      simp only at hv63 hxv'
      simp only [freeVars] at hr
      have hxV : (env.w (oAw env.w + 4 * k + 2)) ≤ (env.w (oAw env.w + 4 * k)) := UInt64.le_iff_toNat_le.2 hxv'
      simp only [hw, beq_self_eq_true, ↓reduceIte]
      have hacc : ∀ a : Model env, (pairProd (H := Model env) (zb + zpos) rpos (env.w (oAw env.w + 4 * k + 2)) 0
          (ClaimBatchC.Ops.mul a (eqAtC (zb + zpos + (env.w (oAw env.w + 4 * k + 2))) ((env.w (oAw env.w + 4 * k)) - (env.w (oAw env.w + 4 * k + 2))) (env.w (oAw env.w + 4 * k + 3)))) : F)
          = mul (mul a (eqAt (vecN env.x (zb + zpos + (env.w (oAw env.w + 4 * k + 2))) ((env.w (oAw env.w + 4 * k)).toNat - (env.w (oAw env.w + 4 * k + 2)).toNat)) (env.w (oAw env.w + 4 * k + 3)).toNat))
            (eqPt (vecN env.x (zb + zpos) (env.w (oAw env.w + 4 * k + 2)).toNat) (vecN env.x rpos (env.w (oAw env.w + 4 * k + 2)).toNat)) := by
        intro a
        rw [pairProd_zero h2, mul_def, eqAtC_eq h2 _ _ _ (by rw [u_sub hxv']; omega), u_sub hxv']
      have hspec : axesVal (vecN env.x (zb + zpos) (Piece.vars (((env.w (oAw env.w + 4 * k)).toNat, Cover.block (env.w (oAw env.w + 4 * k + 2)).toNat
            (env.w (oAw env.w + 4 * k + 3)).toNat) :: axesFrom env.w (k + 1).toNat m)))
          (vecN env.x rpos (nc.toNat - rpos.toNat)) sel.toNat
          (((env.w (oAw env.w + 4 * k)).toNat, Cover.block (env.w (oAw env.w + 4 * k + 2)).toNat (env.w (oAw env.w + 4 * k + 3)).toNat) :: axesFrom env.w (k + 1).toNat m)
          = mul (mul (eqAt (vecN env.x (zb + zpos + (env.w (oAw env.w + 4 * k + 2))) ((env.w (oAw env.w + 4 * k)).toNat - (env.w (oAw env.w + 4 * k + 2)).toNat)) (env.w (oAw env.w + 4 * k + 3)).toNat)
              (eqPt (vecN env.x (zb + zpos) (env.w (oAw env.w + 4 * k + 2)).toNat) (vecN env.x rpos (env.w (oAw env.w + 4 * k + 2)).toNat)))
            (axesVal (vecN env.x (zb + (zpos + (env.w (oAw env.w + 4 * k)))) (Piece.vars (axesFrom env.w (k + 1).toNat m)))
              (vecN env.x (rpos + (env.w (oAw env.w + 4 * k + 2))) (nc.toNat - (rpos + (env.w (oAw env.w + 4 * k + 2))).toNat)) sel.toNat (axesFrom env.w (k + 1).toNat m)) := by
        have hrx : (rpos + (env.w (oAw env.w + 4 * k + 2))).toNat = rpos.toNat + (env.w (oAw env.w + 4 * k + 2)).toNat := u_add (by omega)
        rw [piece_vars_cons, axesVal, vecN_take _ _ _ _ (by omega), vecN_take _ _ _ _ hxv',
          vecN_drop, UInt64.ofNat_toNat, vecN_take _ _ _ _ (by omega), vecN_drop, vecN_drop, UInt64.ofNat_toNat,
          UInt64.ofNat_toNat, hrx, UInt64.add_assoc, Nat.sub_sub]
        congr 3 <;> (try simp only) <;> first | exact UInt64.add_assoc _ _ _ | omega
      have ih' := fun a => ih (k + 1) (zpos + (env.w (oAw env.w + 4 * k))) (rpos + (env.w (oAw env.w + 4 * k + 2))) a hk'
          (by rw [hm']) haxr (by rw [u_add (by omega)]; omega)
      rw [hspec]
      refine (ite_isZero _ _ _ (fun hz => ?_)).trans ?_
      · rw [ih', hz, zero_mul]; rfl
      · rw [ih', hacc]
        simp only [mul_assoc]
    · have hA : axisAt env.w k = ((env.w (oAw env.w + 4 * k)).toNat, .rep (env.w (oAw env.w + 4 * k + 2)).toNat) := by
        simp only [axisAt, hw, ↓reduceIte]
      rw [hA] at hax0 hr ⊢
      obtain ⟨hv63, -⟩ := hax0
      simp only at hv63
      simp only [freeVars] at hr
      have hne : (env.w (oAw env.w + 4 * k + 1) == 0) = false := by simpa using hw
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1) (zpos + (env.w (oAw env.w + 4 * k))) rpos _ hk' (by rw [hm']) haxr hr, piece_vars_cons, axesVal,
        vecN_take _ _ _ _ (by omega), vecN_drop, UInt64.ofNat_toNat, Nat.add_sub_cancel_left,
        mul_def, add_def, one_def, prefixAt_eq h2 _ _ _ (by omega), sub_char2 h2, mul_assoc, UInt64.add_assoc zb zpos]

/-- `Σ` of a list. -/
def sumL (l : List F) : F := l.foldr add zero

theorem piecesGo_eq (zb rb nc qEnd q : UInt64) (acc : Model env) (hq : q ≤ qEnd) :
    (piecesGo (H := Model env) zb rb nc qEnd q acc : F)
      = add acc (sumL ((List.range' q.toNat (qEnd.toNat - q.toNat)).map fun j =>
          (pieceTerm (H := Model env) zb rb nc (UInt64.ofNat j) : F))) := by
  generalize hm : qEnd.toNat - q.toNat = m
  induction m generalizing q acc with
  | zero =>
    have h : ¬ q < qEnd := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [piecesGo, dite_eq_right_of_eq_false (eq_false h)]
    simp [sumL, add_zero]
  | succ m ih =>
    have h : q < qEnd := UInt64.lt_iff_toNat_lt.2 (by omega)
    rw [piecesGo, dite_eq_left_of_eq_true (eq_true h), ih (q + 1) _ (UInt64.le_iff_toNat_le.2 (by
      rw [toNat_succ h]; have := UInt64.lt_iff_toNat_lt.1 h; omega)) (by rw [toNat_succ h]; omega)]
    rw [List.range'_succ, List.map_cons, UInt64.ofNat_toNat, toNat_succ h]
    simp only [sumL, List.foldr_cons, add_def]
    rw [add_assoc]

theorem segsGo_eq (zb rb n nc nS s : UInt64) (acc : Model env) (hs : s ≤ nS) :
    (segsGo (H := Model env) zb rb n nc nS s acc : F)
      = add acc (sumL ((List.range' s.toNat (nS.toNat - s.toNat)).map fun j =>
          let o := 6 + 4 * UInt64.ofNat j
          let v := env.w (o + 1)
          mul (eqAtC (H := Model env) (zb + v) (n - v) (env.w o >>> v))
            (piecesGo (H := Model env) zb rb nc (env.w (o + 2) + env.w (o + 3)) (env.w (o + 2)) ClaimBatchC.zero))) := by
  generalize hm : nS.toNat - s.toNat = m
  induction m generalizing s acc with
  | zero =>
    have h : ¬ s < nS := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [segsGo, dite_eq_right_of_eq_false (eq_false h)]
    simp [sumL, add_zero]
  | succ m ih =>
    have h : s < nS := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hs' : s + 1 ≤ nS := UInt64.le_iff_toNat_le.2 (by rw [toNat_succ h]; have := UInt64.lt_iff_toNat_lt.1 h; omega)
    have hm' : nS.toNat - (s + 1).toNat = m := by rw [toNat_succ h]; omega
    rw [segsGo, dite_eq_left_of_eq_true (eq_true h)]
    refine (ite_isZero _ _ _ (fun hz => ?_)).trans ?_
    · rw [ih (s + 1) _ hs' hm', ih (s + 1) _ hs' hm', add_def, mul_def, hz, zero_mul, add_zero]
    · rw [ih (s + 1) _ hs' hm', List.range'_succ, List.map_cons, UInt64.ofNat_toNat, toNat_succ h]
      simp only [sumL, List.foldr_cons, add_def]
      rw [add_assoc]
      rfl

theorem batchGo_eq (zb rb n K : UInt64) (γ : Model env) (i : UInt64) (pw acc : Model env) (hi : i ≤ K) :
    (batchGo (H := Model env) zb rb n K γ i pw acc : F)
      = add acc (mul pw (rlc γ ((List.range' i.toNat (K.toNat - i.toNat)).map fun j =>
          (claimWeight (H := Model env) (zb + UInt64.ofNat j * n) rb : F)))) := by
  generalize hm : K.toNat - i.toNat = m
  induction m generalizing i pw acc with
  | zero =>
    have h : ¬ i < K := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [batchGo, dite_eq_right_of_eq_false (eq_false h)]
    simp only [List.range'_zero, List.map_nil]
    show _ = add acc (mul pw zero)
    rw [mul_zero, add_zero]
  | succ m ih =>
    have h : i < K := UInt64.lt_iff_toNat_lt.2 (by omega)
    rw [batchGo, dite_eq_left_of_eq_true (eq_true h), ih (i + 1) _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [toNat_succ h]; have := UInt64.lt_iff_toNat_lt.1 h; omega)) (by rw [toNat_succ h]; omega)]
    rw [List.range'_succ, List.map_cons, toNat_succ h, UInt64.ofNat_toNat]
    show add (add acc (mul pw _)) (mul (mul pw γ) _) = add acc (mul pw (add _ (mul γ _)))
    rw [add_assoc, left_distrib, mul_assoc]
    rfl

end loops

/-! ## The specification's weight, as the code computes it -/

section spec

theorem eqPt_append : ∀ (a b ρ : List F), a.length ≤ ρ.length →
    eqPt (a ++ b) ρ = mul (eqPt a (ρ.take a.length)) (eqPt b (ρ.drop a.length))
  | [], b, ρ, _ => by simp [eqPt, one_mul]
  | a₀ :: a, b, [], h => by simp at h
  | a₀ :: a, b, r :: ρ, h => by
    simp only [List.cons_append, eqPt, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    rw [eqPt_append a b ρ (by simpa using h), mul_assoc]

theorem eqPt_bits (h2 : Char2 F) : ∀ (ρ : List F) (k : Nat), eqPt ((lsbBits ρ.length k).map bit) ρ = eqVec ρ k
  | [], _ => rfl
  | r :: ρ, k => by
    simp only [List.length_cons, lsbBits, List.map_cons, eqPt, eqVec, eqPt_bits h2 ρ (k / 2)]
    by_cases hk : k % 2 = 1
    · simp only [hk, decide_true, bit, ↓reduceIte, sub_char2 h2]
      congr 1
      rw [add_self_char2 h2, zero_mul, zero_add, one_mul]
    · simp only [hk, decide_false, bit, Bool.false_eq_true, ↓reduceIte, sub_char2 h2]
      congr 1
      rw [zero_mul, add_zero, add_zero, one_mul]

theorem weightPt_eqPairs' : ∀ (z ρ : List F), weightPt (eqPairs z) ρ = eqPt z ρ
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | z₀ :: z, r :: ρ => by
    show mul (add (mul (sub one r) (sub one z₀)) (mul r z₀)) (weightPt (eqPairs z) ρ) = _
    rw [weightPt_eqPairs' z ρ]
    simp only [eqPt]
    rw [mul_comm (sub one r), mul_comm r]

/-- **A piece's weight times its committed point's `eq` is `axesVal`.** -/
theorem axesVal_eq (h2 : Char2 F) : ∀ (p : Piece) (z ρ : List F) (sel m : Nat), Piece.WF p →
    z.length = Piece.vars p → ρ.length = freeVars p + m →
    mul (pieceWeight p z) (eqPt (piecePoint p z ++ (lsbBits m sel).map bit) ρ) = axesVal z ρ sel p
  | [], z, ρ, sel, m, _, _, hρ => by
    simp only [pieceWeight, piecePoint, List.nil_append, axesVal, one_mul]
    simp only [freeVars, Nat.zero_add] at hρ
    rw [← hρ, eqPt_bits h2]
  | (v, .block f s) :: p, z, ρ, sel, m, hwf, hz, hρ => by
    obtain ⟨hf, hwf⟩ := hwf
    rw [piece_vars_cons] at hz
    simp only [freeVars] at hρ
    have hzv : (z.take v).length = v := by simp [List.length_take]; omega
    have hft : ((z.take v).take f).length = f := by simp [List.length_take]; omega
    simp only [pieceWeight, piecePoint, axesVal]
    rw [List.append_assoc, eqPt_append _ _ _ (by rw [hft]; omega), hft,
      ← axesVal_eq h2 p (z.drop v) (ρ.drop f) sel m hwf (by simp [List.length_drop]; omega)
        (by simp [List.length_drop]; omega)]
    field_alg
  | (v, .rep live) :: p, z, ρ, sel, m, hwf, hz, hρ => by
    rw [piece_vars_cons] at hz
    simp only [freeVars] at hρ
    simp only [pieceWeight, piecePoint, axesVal]
    rw [← axesVal_eq h2 p (z.drop v) ρ sel m hwf (by simp [List.length_drop]; omega) hρ, mul_assoc]

/-- One piece's term of a tiled claim: the word's `eq` times `axesVal` of its axes. -/
theorem piece_term (h2 : Char2 F) (p : Placed) (vars nc : Nat) (hp : p.WF vars nc) (zs ρ : List F)
    (hzs : zs.length = vars) (hρ : ρ.length = nc) :
    mul (pieceWeight p.piece zs) (weightPt (eqPairs (piecePoint p.piece zs ++ (p.selBits nc).map bit)) ρ)
      = mul (eqPt (zs.take 6) (ρ.take 6)) (axesVal (zs.drop 6) (ρ.drop 6) p.sel p.axes) := by
  obtain ⟨hwf, hv, hpn⟩ := hp
  simp only [Placed.vars] at hpn
  have h6 : (zs.take 6).length = 6 := by simp [List.length_take]; omega
  rw [weightPt_eqPairs']
  simp only [Placed.piece, wordAxis, pieceWeight, piecePoint, Placed.selBits, Placed.vars]
  have hd : (zs.take 6).drop 6 = [] := List.drop_eq_nil_of_le (by simp [h6])
  rw [hd, List.take_take, Nat.min_self, List.append_assoc, eqPt_append _ _ _ (by rw [h6]; omega), h6,
    ← axesVal_eq h2 p.axes (zs.drop 6) (ρ.drop 6) p.sel (nc - (6 + freeVars p.axes)) hwf
      (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)]
  simp only [eqAt, ↓reduceIte, one_mul]
  field_alg

theorem termsPt_sum (ρ : List F) : ∀ (ts : List (F × Weight F)),
    termsPt ts ρ = sumL (ts.map fun t => mul t.1 (weightPt t.2 ρ))
  | [] => rfl
  | (c, w) :: ts => by
    show add (mul c (weightPt w ρ)) (termsPt ts ρ) = add _ (sumL _)
    rw [termsPt_sum ρ ts]

theorem sumL_append (a b : List F) : sumL (a ++ b) = add (sumL a) (sumL b) := by
  induction a with
  | nil => show sumL b = add zero _; rw [zero_add]
  | cons x a ih => show add x (sumL (a ++ b)) = add (add x (sumL a)) _; rw [ih, add_assoc]

theorem sumL_mul {α : Type} (c : F) (f : α → F) : ∀ (l : List α),
    sumL (l.map fun a => mul c (f a)) = mul c (sumL (l.map f))
  | [] => by show (zero : F) = mul c zero; rw [mul_zero]
  | a :: l => by
    show add (mul c (f a)) (sumL (l.map _)) = mul c (add (f a) (sumL (l.map f)))
    rw [sumL_mul c f l, left_distrib]

theorem sumL_congr {α : Type} (f g : α → F) : ∀ (l : List α), (∀ a ∈ l, f a = g a) →
    sumL (l.map f) = sumL (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    show add (f a) (sumL (l.map f)) = add (g a) (sumL (l.map g))
    rw [h a (List.mem_cons_self ..), sumL_congr f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- **The tiling weight of a tiled shape, factored as the code computes it.** -/
theorem weight_tiled (h2 : Char2 F) (L : Shape) (hL : L.WF) (ht : L.tiled = true) (z ρ : List F)
    (hz : z.length = L.bitVars) (hρ : ρ.length = L.committedVars) :
    L.weight z ρ = mul (eqPt (z.take 6) (ρ.take 6)) (sumL (L.segs.map fun s => mul (eqAt (z.drop s.vars) s.sel)
      (sumL (s.pieces.map fun p => axesVal ((z.take s.vars).drop 6) (ρ.drop 6) p.sel p.axes)))) := by
  unfold Shape.weight Shape.terms
  simp only [ht, ↓reduceIte]
  rw [← sumL_mul]
  have hsegs := hL.2
  generalize L.segs = segs at hsegs ⊢
  induction segs with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, termsPt_sum, List.map_append, sumL_append, ← termsPt_sum, ← termsPt_sum,
      ih (fun s' h => hsegs s' (List.mem_cons_of_mem _ h)), List.map_cons]
    show _ = add _ (sumL _)
    congr 1
    obtain ⟨hs6, hsn, hps⟩ := hsegs s (List.mem_cons_self ..)
    rw [termsPt_sum]
    simp only [Seg.terms, tiledTerms, Seg.tiles, List.map_map, Function.comp_def, mul_assoc]
    rw [sumL_mul, ← sumL_mul, sumL_congr _ _ s.pieces (fun p hp => by
      rw [piece_term h2 p s.vars L.committedVars (hps p hp) (z.take s.vars) ρ
        (by simp [List.length_take]; omega) hρ, List.take_take, Nat.min_eq_left hs6])]
    rw [sumL_mul, sumL_mul]
    field_alg

theorem weight_untiled (L : Shape) (ht : L.tiled = false) (z ρ : List F) : L.weight z ρ = eqPt z ρ := by
  unfold Shape.weight Shape.terms
  rw [ht]
  show add (mul one (weightPt (eqPairs z) ρ)) zero = _
  rw [one_mul, add_zero, weightPt_eqPairs']

end spec

/-! ## The words as a shape, and the bounds the code checks -/

/-- Piece `q` of the words. -/
def pieceOfW (w : UInt64 → UInt64) (q : UInt64) : Placed :=
  ⟨axesFrom w (w (oPw w + 3 * q + 1)).toNat (w (oPw w + 3 * q + 2)).toNat, (w (oPw w + 3 * q)).toNat⟩

/-- Segment `s` of the words. -/
def segOfW (w : UInt64 → UInt64) (s : UInt64) : Seg :=
  ⟨(w (6 + 4 * s)).toNat, (w (6 + 4 * s + 1)).toNat,
    (List.range' (w (6 + 4 * s + 2)).toNat (w (6 + 4 * s + 3)).toNat).map fun q => pieceOfW w (UInt64.ofNat q)⟩

/-- **The layout the words describe**, read where `ClaimBatchC` reads them. -/
def decode (w : UInt64 → UInt64) : Shape :=
  ⟨(w 1).toNat, (w 2).toNat, w 0 != 0, (List.range' 0 (w 3).toNat).map fun s => segOfW w (UInt64.ofNat s)⟩

/-- What `wordsOk` establishes of piece `q` of a segment of `v` variables. -/
structure PieceFacts (w : UInt64 → UInt64) (v : Nat) (q : UInt64) : Prop where
  fit : (w (oPw w + 3 * q + 1)).toNat + (w (oPw w + 3 * q + 2)).toNat < 2 ^ 64
  ax : ∀ a ∈ (pieceOfW w q).axes, AxOk a
  vars : 6 + Piece.vars (pieceOfW w q).axes = v
  free : 6 + freeVars (pieceOfW w q).axes ≤ (w 2).toNat

/-- What `wordsOk` establishes of segment `s`. -/
structure SegFacts (w : UInt64 → UInt64) (s : UInt64) : Prop where
  six : 6 ≤ (w (6 + 4 * s + 1)).toNat
  le : (w (6 + 4 * s + 1)).toNat ≤ (w 1).toNat
  fit : (w (6 + 4 * s + 2)).toNat + (w (6 + 4 * s + 3)).toNat < 2 ^ 64
  pieces : ∀ q, (w (6 + 4 * s + 2)).toNat ≤ q → q < (w (6 + 4 * s + 2)).toNat + (w (6 + 4 * s + 3)).toNat →
    PieceFacts w (w (6 + 4 * s + 1)).toNat (UInt64.ofNat q)

/-- What `wordsOk` establishes of the words. -/
structure Facts (w : UInt64 → UInt64) : Prop where
  n6 : 6 ≤ (w 1).toNat
  n63 : (w 1).toNat ≤ 63
  nc63 : (w 2).toNat ≤ 63
  nc6 : 6 ≤ (w 2).toNat
  untiled : w 0 = 0 → w 1 = w 2
  segs : ∀ j, j < (w 3).toNat → SegFacts w (UInt64.ofNat j)

section facts

variable {env : Env F}

omit [LawfulCommRing F] in
theorem allFrom_spec (n : UInt64) (p : UInt64 → Bool) (i : UInt64) (h : allFrom n p i = true) :
    ∀ j : Nat, i.toNat ≤ j → j < n.toNat → p (UInt64.ofNat j) = true := by
  generalize hm : n.toNat - i.toNat = m at h
  induction m generalizing i with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    have hi : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    rw [allFrom, dite_eq_left_of_eq_true (eq_true hi)] at h
    split at h
    · next hp =>
      intro j h1 h2
      by_cases hj : j = i.toNat
      · subst hj; rw [UInt64.ofNat_toNat]; exact hp
      · exact ih (i + 1) h (by rw [toNat_succ hi]; omega) j (by rw [toNat_succ hi]; omega) h2
    · exact absurd h (by simp)

omit [LawfulCommRing F] in
theorem vars_le : ∀ (p : Piece), (∀ a ∈ p, a.1 ≤ 63) → Piece.vars p ≤ 63 * p.length
  | [], _ => by simp [Piece.vars]
  | a :: p, h => by
    rw [piece_vars_cons]
    have := vars_le p (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have := h a (List.mem_cons_self ..)
    simp only [List.length_cons]; omega

omit [LawfulCommRing F] in
theorem free_le : ∀ (p : Piece), (∀ a ∈ p, AxOk a) → freeVars p ≤ Piece.vars p
  | [], _ => by simp [Piece.vars, freeVars]
  | (v, .block f s) :: p, h => by
    rw [piece_vars_cons]
    have := free_le p (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have := (h _ (List.mem_cons_self ..)).2 f s rfl
    simp only [freeVars]; omega
  | (v, .rep live) :: p, h => by
    rw [piece_vars_cons]
    have := free_le p (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [freeVars]; omega

theorem axesVarsFrom_eq (kEnd k acc : UInt64)
    (hax : ∀ a ∈ axesFrom env.w k.toNat (kEnd.toNat - k.toNat), a.1 ≤ 63)
    (hacc : acc.toNat + 63 * (kEnd.toNat - k.toNat) < 2 ^ 64) :
    (axesVarsFrom (Model env) kEnd k acc).toNat = acc.toNat + Piece.vars (axesFrom env.w k.toNat (kEnd.toNat - k.toNat)) := by
  generalize hm : kEnd.toNat - k.toNat = m at hax hacc ⊢
  induction m generalizing k acc with
  | zero =>
    have h : ¬ k < kEnd := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [axesVarsFrom, dite_eq_right_of_eq_false (eq_false h)]
    simp [axesFrom, Piece.vars]
  | succ m ih =>
    have h : k < kEnd := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hhead : axesFrom env.w k.toNat (m + 1) = axisAt env.w k :: axesFrom env.w (k + 1).toNat m := by
      rw [axesFrom_succ, UInt64.ofNat_toNat, toNat_succ h]
    rw [hhead] at hax
    have h0 := hax _ (List.mem_cons_self ..)
    simp only [axisAt] at h0
    rw [axesVarsFrom, dite_eq_left_of_eq_true (eq_true h)]
    have hadd : (acc + rd (Model env) (oA (Model env) + 4 * k)).toNat = acc.toNat + (env.w (oAw env.w + 4 * k)).toNat :=
      u_add (by show acc.toNat + (env.w (oAw env.w + 4 * k)).toNat < 2 ^ 64; omega)
    rw [ih (k + 1) _ (by rw [toNat_succ h]; omega) (fun a ha => hax a (List.mem_cons_of_mem _ ha))
      (by rw [hadd]; omega), hadd, hhead, piece_vars_cons]
    simp only [axisAt]
    omega

theorem axesFreeFrom_eq (kEnd k acc : UInt64)
    (hax : ∀ a ∈ axesFrom env.w k.toNat (kEnd.toNat - k.toNat), AxOk a)
    (hacc : acc.toNat + 63 * (kEnd.toNat - k.toNat) < 2 ^ 64) :
    (axesFreeFrom (Model env) kEnd k acc).toNat = acc.toNat + freeVars (axesFrom env.w k.toNat (kEnd.toNat - k.toNat)) := by
  generalize hm : kEnd.toNat - k.toNat = m at hax hacc ⊢
  induction m generalizing k acc with
  | zero =>
    have h : ¬ k < kEnd := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [axesFreeFrom, dite_eq_right_of_eq_false (eq_false h)]
    simp [axesFrom, freeVars]
  | succ m ih =>
    have h : k < kEnd := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hhead : axesFrom env.w k.toNat (m + 1) = axisAt env.w k :: axesFrom env.w (k + 1).toNat m := by
      rw [axesFrom_succ, UInt64.ofNat_toNat, toNat_succ h]
    rw [hhead] at hax
    obtain ⟨h63, hfv⟩ := hax _ (List.mem_cons_self ..)
    rw [axesFreeFrom, dite_eq_left_of_eq_true (eq_true h)]
    simp only [rd, word_def, oA_model]
    by_cases hw : env.w (oAw env.w + 4 * k + 1) = 0
    · have hA : axisAt env.w k = ((env.w (oAw env.w + 4 * k)).toNat,
          .block (env.w (oAw env.w + 4 * k + 2)).toNat (env.w (oAw env.w + 4 * k + 3)).toNat) := by
        simp only [axisAt, hw, ↓reduceIte]
      have hx := hfv _ _ (by rw [hA])
      rw [hA] at h63 hx
      simp only at h63 hx
      simp only [hw, beq_self_eq_true, ↓reduceIte]
      have hadd : (acc + env.w (oAw env.w + 4 * k + 2)).toNat = acc.toNat + (env.w (oAw env.w + 4 * k + 2)).toNat :=
        u_add (by omega)
      rw [ih (k + 1) _ (by rw [toNat_succ h]; omega) (fun a ha => hax a (List.mem_cons_of_mem _ ha))
        (by rw [hadd]; omega), hadd, hhead, hA]
      simp only [freeVars]
      omega
    · have hA : axisAt env.w k = ((env.w (oAw env.w + 4 * k)).toNat, .rep (env.w (oAw env.w + 4 * k + 2)).toNat) := by
        simp only [axisAt, hw, ↓reduceIte]
      have hne : (env.w (oAw env.w + 4 * k + 1) == 0) = false := by simpa using hw
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hadd : (acc + 0).toNat = acc.toNat := by simp
      rw [ih (k + 1) _ (by rw [toNat_succ h]; omega) (fun a ha => hax a (List.mem_cons_of_mem _ ha))
        (by rw [hadd]; omega), hadd, hhead, hA]
      simp only [freeVars]

theorem axisOk_ok (a : UInt64) (h : axisOk (Model env) a = true) : AxOk (axisAt env.w a) := by
  simp only [axisOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h63, ht⟩ := h
  refine ⟨(UInt64.le_iff_toNat_le.1 (of_decide_eq_true h63) : (env.w (oAw env.w + 4 * a)).toNat ≤ 63),
    fun f s hb => ?_⟩
  simp only [axisAt] at hb ⊢
  split at hb
  · next hw =>
    cases hb
    rcases ht with ht | ht
    · have : env.w (oAw env.w + 4 * a + 1) = 1 := beq_iff_eq.1 ht
      rw [hw] at this; exact absurd this (by decide)
    · exact (UInt64.le_iff_toNat_le.1 (of_decide_eq_true ht.2) :
        (env.w (oAw env.w + 4 * a + 2)).toNat ≤ (env.w (oAw env.w + 4 * a)).toNat)
  · cases hb

theorem wordsOk_facts (hok : wordsOk (Model env) = true) : Facts env.w := by
  simp only [wordsOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn6, hn⟩, hnc⟩, hnc6⟩, hut⟩, hS⟩, hP⟩, hA⟩, hax⟩, hseg⟩ := hok
  have hn6' : 6 ≤ (env.w 1).toNat := UInt64.le_iff_toNat_le.1 (of_decide_eq_true hn6)
  have hn' : (env.w 1).toNat ≤ 63 := UInt64.le_iff_toNat_le.1 (of_decide_eq_true hn)
  have hnc' : (env.w 2).toNat ≤ 63 := UInt64.le_iff_toNat_le.1 (of_decide_eq_true hnc)
  have hnc6' : 6 ≤ (env.w 2).toNat := UInt64.le_iff_toNat_le.1 (of_decide_eq_true hnc6)
  have hS' : (env.w 3).toNat < 2 ^ 24 := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true hS)
  have hP' : (env.w 4).toNat < 2 ^ 24 := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true hP)
  have hA' : (env.w 5).toNat < 2 ^ 24 := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true hA)
  have haxAll : ∀ a : Nat, a < (env.w 5).toNat → AxOk (axisAt env.w (UInt64.ofNat a)) := fun a ha =>
    axisOk_ok _ (allFrom_spec _ _ 0 hax a (by simp) ha)
  refine ⟨hn6', hn', hnc', hnc6', fun h0 => ?_, fun j hj => ?_⟩
  · simp only [Bool.or_eq_true, isTiled, bne_iff_ne, ne_eq] at hut
    rcases hut with h | h
    · exact absurd h0 h
    · exact beq_iff_eq.1 h
  · have hsj := allFrom_spec _ _ 0 hseg j (by simp) hj
    simp only [segOk, Bool.and_eq_true] at hsj
    obtain ⟨⟨⟨⟨h6, hvn⟩, hfp⟩, hnp⟩, hpc⟩ := hsj
    have h6' : 6 ≤ (env.w (6 + 4 * UInt64.ofNat j + 1)).toNat := UInt64.le_iff_toNat_le.1 (of_decide_eq_true h6)
    have hvn' : (env.w (6 + 4 * UInt64.ofNat j + 1)).toNat ≤ (env.w 1).toNat :=
      UInt64.le_iff_toNat_le.1 (of_decide_eq_true hvn)
    have hfp' : (env.w (6 + 4 * UInt64.ofNat j + 2)).toNat ≤ (env.w 4).toNat :=
      UInt64.le_iff_toNat_le.1 (of_decide_eq_true hfp)
    have hnp' : (env.w (6 + 4 * UInt64.ofNat j + 3)).toNat ≤ (env.w 4 - env.w (6 + 4 * UInt64.ofNat j + 2)).toNat :=
      UInt64.le_iff_toNat_le.1 (of_decide_eq_true hnp)
    rw [u_sub hfp'] at hnp'
    have hfit : (env.w (6 + 4 * UInt64.ofNat j + 2)).toNat + (env.w (6 + 4 * UInt64.ofNat j + 3)).toNat < 2 ^ 64 := by
      omega
    refine ⟨h6', hvn', hfit, fun q hq1 hq2 => ?_⟩
    have hpq := allFrom_spec _ _ _ hpc q hq1
      (by show q < (env.w (6 + 4 * UInt64.ofNat j + 2) + env.w (6 + 4 * UInt64.ofNat j + 3)).toNat
          rw [u_add hfit]; exact hq2)
    simp only [pieceOk, Bool.and_eq_true] at hpq
    obtain ⟨⟨⟨hfa, hna⟩, hvars⟩, hfree⟩ := hpq
    have hfa' : (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)).toNat ≤ (env.w 5).toNat :=
      UInt64.le_iff_toNat_le.1 (of_decide_eq_true hfa)
    have hna' : (env.w (oPw env.w + 3 * UInt64.ofNat q + 2)).toNat
        ≤ (env.w 5 - env.w (oPw env.w + 3 * UInt64.ofNat q + 1)).toNat :=
      UInt64.le_iff_toNat_le.1 (of_decide_eq_true hna)
    rw [u_sub hfa'] at hna'
    have hafit : (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)).toNat + (env.w (oPw env.w + 3 * UInt64.ofNat q + 2)).toNat
        < 2 ^ 64 := by omega
    have hend : (env.w (oPw env.w + 3 * UInt64.ofNat q + 1) + env.w (oPw env.w + 3 * UInt64.ofNat q + 2)).toNat
        - (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)).toNat = (env.w (oPw env.w + 3 * UInt64.ofNat q + 2)).toNat := by
      rw [u_add hafit]; omega
    have hax' : ∀ a ∈ (pieceOfW env.w (UInt64.ofNat q)).axes, AxOk a := by
      intro a ha
      simp only [pieceOfW, axesFrom, List.mem_map, List.mem_range'] at ha
      obtain ⟨i, ⟨k, hk, rfl⟩, rfl⟩ := ha
      exact haxAll _ (by omega)
    have hlen : (pieceOfW env.w (UInt64.ofNat q)).axes.length = (env.w (oPw env.w + 3 * UInt64.ofNat q + 2)).toNat := by
      simp [pieceOfW, axesFrom]
    have hvle := vars_le _ (fun a ha => (hax' a ha).1)
    have hfle := free_le _ hax'
    rw [hlen] at hvle
    have hV := axesVarsFrom_eq (env := env) _ _ 0 (by rw [hend]; exact fun a ha => (hax' a ha).1)
      (by rw [hend]; simp; omega)
    have hF := axesFreeFrom_eq (env := env) _ _ 0 (by rw [hend]; exact hax') (by rw [hend]; simp; omega)
    rw [hend] at hV hF
    simp only [UInt64.toNat_zero, Nat.zero_add] at hV hF
    refine ⟨hafit, hax', ?_, ?_⟩
    · have hv' : axesVarsFrom (Model env) (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)
          + env.w (oPw env.w + 3 * UInt64.ofNat q + 2)) (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)) 0 + 6
          = env.w (6 + 4 * UInt64.ofNat j + 1) := beq_iff_eq.1 hvars
      have hv := congrArg UInt64.toNat hv'
      rw [u_add (by rw [hV]; simp [pieceOfW] at hvle ⊢; omega), hV] at hv
      simp only [pieceOfW] at hv ⊢
      have : (6 : UInt64).toNat = 6 := rfl
      omega
    · have hf : (6 + axesFreeFrom (Model env) (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)
          + env.w (oPw env.w + 3 * UInt64.ofNat q + 2)) (env.w (oPw env.w + 3 * UInt64.ofNat q + 1)) 0).toNat
          ≤ (env.w 2).toNat := UInt64.le_iff_toNat_le.1 (of_decide_eq_true hfree)
      rw [u_add (by rw [hF]; simp [pieceOfW] at hvle hfle ⊢; omega), hF] at hf
      simp only [pieceOfW] at hf ⊢
      have : (6 : UInt64).toNat = 6 := rfl
      omega

omit [LawfulCommRing F] in
theorem wf_of_axOk : ∀ (p : Piece), (∀ a ∈ p, AxOk a) → Piece.WF p
  | [], _ => trivial
  | (_, .block f s) :: p, h => ⟨(h _ (List.mem_cons_self ..)).2 f s rfl, wf_of_axOk p (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩
  | (_, .rep _) :: p, h => wf_of_axOk p (fun b hb => h b (List.mem_cons_of_mem _ hb))

omit [LawfulCommRing F] in
/-- **Words the code accepts describe a well-formed shape**, so `ClaimBatchSpec.mle_logical` and
`ClaimBatchSpec.shape_claim_batch_sound` apply to `decode w`. -/
theorem facts_wf {w : UInt64 → UInt64} (hf : Facts w) : (decode w).WF := by
  refine ⟨fun ht => ?_, fun s hs => ?_⟩
  · have h0 : w 0 = 0 := by simpa [decode] using ht
    show (w 2).toNat = (w 1).toNat
    rw [hf.untiled h0]
  · simp only [decode, List.mem_map, List.mem_range'] at hs
    obtain ⟨j, ⟨i, hi, rfl⟩, rfl⟩ := hs
    have sf := hf.segs (0 + 1 * i) (by omega)
    refine ⟨sf.six, sf.le, fun p hp => ?_⟩
    simp only [segOfW, List.mem_map, List.mem_range'] at hp
    obtain ⟨q, ⟨k, hk, rfl⟩, rfl⟩ := hp
    have pf := sf.pieces ((w (6 + 4 * UInt64.ofNat (0 + 1 * i) + 2)).toNat + 1 * k) (by omega) (by omega)
    exact ⟨wf_of_axOk _ pf.ax, pf.vars, pf.free⟩

theorem pieceTerm_eq (h2 : Char2 F) (zb rb nc q : UInt64) (v : Nat) (hf : PieceFacts env.w v q)
    (hnc : nc = env.w 2) (hnc63 : nc.toNat ≤ 63) (hrb : rb.toNat + 64 ≤ 2 ^ 64) :
    (pieceTerm (H := Model env) zb rb nc q : F)
      = axesVal (vecN env.x (zb + 6) (Piece.vars (pieceOfW env.w q).axes)) (vecN env.x (rb + 6) (nc.toNat - 6))
          (pieceOfW env.w q).sel (pieceOfW env.w q).axes := by
  subst hnc
  have hend : (env.w (oPw env.w + 3 * q + 1) + env.w (oPw env.w + 3 * q + 2)).toNat
      - (env.w (oPw env.w + 3 * q + 1)).toNat = (env.w (oPw env.w + 3 * q + 2)).toNat := by
    rw [u_add hf.fit]; omega
  have hre : (rb + env.w 2).toNat = rb.toNat + (env.w 2).toNat := u_add (by omega)
  have hr6 : (rb + 6).toNat = rb.toNat + 6 := u_add (by simp; omega)
  have h := axesGo_eq (env := env) h2 zb (rb + env.w 2) (env.w (oPw env.w + 3 * q))
    (env.w (oPw env.w + 3 * q + 1) + env.w (oPw env.w + 3 * q + 2)) (env.w (oPw env.w + 3 * q + 1)) 6 (rb + 6)
    ClaimBatchC.one (UInt64.le_iff_toNat_le.2 (by rw [u_add hf.fit]; omega))
    (by rw [hend]; exact hf.ax)
    (by rw [hend, hre, hr6]; have := hf.free; simp only [pieceOfW] at this; omega)
  rw [hend, hre, hr6, show rb.toNat + (env.w 2).toNat - (rb.toNat + 6) = (env.w 2).toNat - 6 by omega] at h
  show (axesGo (H := Model env) zb (rb + env.w 2) (env.w (oPw env.w + 3 * q))
    (env.w (oPw env.w + 3 * q + 1) + env.w (oPw env.w + 3 * q + 2)) (env.w (oPw env.w + 3 * q + 1)) 6 (rb + 6)
    ClaimBatchC.one : F) = _
  rw [h, one_def, one_mul]
  rfl

/-- **The compiled tiling weight is the specification's.** In characteristic two, for words the
code accepts, the weight it computes for the claim whose logical point is the `n` coordinates
from `zb` is `(decode w).weight` of that point at the committed point `ρ` (the `nc` coordinates
from `rb`). The hypothesis `hok` is the code's own check (`cb_words_ok`, and the first check of
`receive`); `h2` holds of `GF(2^320)`; `hrb` says `ρ`'s coordinates are numbered without wrap,
which `batchWeight` gives for fewer than `2 ^ 24` claims (`receive` checks it, `countOk`). -/
theorem claimWeight_eq (h2 : Char2 F) (hok : wordsOk (Model env) = true) (zb rb : UInt64)
    (hrb : rb.toNat + 64 ≤ 2 ^ 64) :
    (claimWeight (H := Model env) zb rb : F)
      = (decode env.w).weight (vecN env.x zb (env.w 1).toNat) (vecN env.x rb (env.w 2).toNat) := by
  have hf := wordsOk_facts hok
  unfold claimWeight
  simp only [nVars, ncVars, nSegs, rd, word_def]
  by_cases ht : env.w 0 = 0
  · have htf : isTiled (Model env) = false := by
      show (env.w 0 != 0) = false
      simp [ht]
    simp only [htf, Bool.false_eq_true, ↓reduceIte]
    rw [weight_untiled _ (by simp [decode, ht]), pairProd_zero h2, one_def, one_mul]
    show eqPt (vecN env.x zb (env.w 1).toNat) (vecN env.x rb (env.w 1).toNat) = _
    rw [hf.untiled ht]
  · have htt : isTiled (Model env) = true := by
      show (env.w 0 != 0) = true
      simp [ht]
    simp only [htt, ↓reduceIte]
    rw [weight_tiled h2 _ (facts_wf hf) (by simp [decode, ht]) _ _ (by rw [vecN_length]; rfl)
      (by rw [vecN_length]; rfl)]
    rw [mul_def, pairProd_zero h2, one_def, one_mul,
      segsGo_eq _ _ _ _ _ _ _ (UInt64.le_iff_toNat_le.2 (by simp)), zero_def, zero_add]
    have h6 : (6 : UInt64).toNat = 6 := rfl
    have hn6 := hf.n6
    have hnc6 := hf.nc6
    congr 1
    · rw [h6, vecN_take _ _ _ _ hn6, vecN_take _ _ _ _ hnc6]
    · simp only [decode, List.map_map, UInt64.toNat_zero, Nat.sub_zero]
      refine sumL_congr _ _ _ (fun j hj => ?_)
      simp only [List.mem_range'] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have sf := hf.segs (0 + 1 * i) (by omega)
      simp only [Function.comp, segOfW, Seg.sel, Nat.zero_add, Nat.one_mul] at sf ⊢
      have hn63 := hf.n63
      have hv64 : (env.w (6 + 4 * UInt64.ofNat i + 1)).toNat < 64 := by have := sf.le; omega
      have hnv : (env.w 1 - env.w (6 + 4 * UInt64.ofNat i + 1)).toNat
          = (env.w 1).toNat - (env.w (6 + 4 * UInt64.ofNat i + 1)).toNat := u_sub sf.le
      rw [eqAtC_eq h2 _ _ _ (by rw [hnv]; omega), hnv, u_shr _ _ hv64, vecN_drop, UInt64.ofNat_toNat,
        piecesGo_eq _ _ _ _ _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_add sf.fit]; omega)), u_add sf.fit,
        Nat.add_sub_cancel_left, zero_add]
      congr 1
      simp only [List.map_map]
      refine sumL_congr _ _ _ (fun q hq => ?_)
      simp only [List.mem_range'] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      have pf := sf.pieces ((env.w (6 + 4 * UInt64.ofNat i + 2)).toNat + 1 * k) (by omega) (by omega)
      simp only [Function.comp]
      rw [pieceTerm_eq h2 _ _ _ _ _ pf rfl hf.nc63 hrb, vecN_take _ _ _ _ sf.le, vecN_drop, vecN_drop, ← pf.vars]
      congr 2
      simp

/-- The claims' logical points as the batch weight reads them: claim `j` is the `n` coordinates
from `j n`. -/
def claimPoints (env : Env F) (K : Nat) : List (List F) :=
  (List.range' 0 K).map fun j => vecN env.x (UInt64.ofNat j * env.w 1) (env.w 1).toNat

/-- `ρ`'s first coordinate in the point of a batch of `K` claims: `K n + 1` (`γ` is `K n`). -/
def rhoAt (env : Env F) (K : UInt64) : UInt64 := K * env.w 1 + 1

theorem rhoAt_fits (hok : wordsOk (Model env) = true) (K : UInt64) (hK : K.toNat < 2 ^ 24) :
    (rhoAt env K).toNat + 64 ≤ 2 ^ 64 := by
  have hn := (wordsOk_facts hok).n63
  have hm : (K * env.w 1).toNat = K.toNat * (env.w 1).toNat := u_mul (by
    have := Nat.mul_le_mul (Nat.le_of_lt hK) hn; omega)
  have : K.toNat * (env.w 1).toNat ≤ 2 ^ 24 * 63 := Nat.mul_le_mul (Nat.le_of_lt hK) hn
  unfold rhoAt
  rw [u_add (by rw [hm]; simp; omega), hm]
  simp; omega

/-- **The compiled batch weight is the specification's** `Σ_i γ^i t_i`, `γ` the point's
coordinate `K n` and `ρ` its `nc` coordinates from `K n + 1`. `hK`: fewer than `2 ^ 24` claims
(`receive` checks it, `countOk`; the Rust caller of `cb_batch_weight` passes its claim count). -/
theorem batchWeight_eq (h2 : Char2 F) (hok : wordsOk (Model env) = true) (K : UInt64) (hK : K.toNat < 2 ^ 24) :
    (ClaimBatchC.batchWeight (H := Model env) K : F)
      = (decode env.w).batchWeight (cx env (K * env.w 1)) (claimPoints env K.toNat)
          (vecN env.x (rhoAt env K) (env.w 2).toNat) := by
  unfold ClaimBatchC.batchWeight
  simp only [nVars, rd, word_def]
  rw [batchGo_eq _ _ _ _ _ 0 _ _ (UInt64.le_iff_toNat_le.2 (by simp)), zero_def, zero_add, one_def, one_mul,
    Shape.batchWeight, claimPoints, List.map_map]
  simp only [UInt64.toNat_zero, Nat.sub_zero, coord_def]
  congr 1
  exact List.map_congr_left (fun j _ => by
    rw [UInt64.zero_add]; exact claimWeight_eq h2 hok _ (rhoAt env K) (rhoAt_fits hok K hK))

/-- The value the export `cb_claim_weight` pushes. -/
theorem claimWeight_pushes (h2 : Char2 F) (hok : wordsOk (Model env) = true) (t : List F) (zb rb : UInt64)
    (hrb : rb.toNat + 64 ≤ 2 ^ 64) :
    ClaimBatchC.Ops.push (H := Model env) t (claimWeight zb rb)
      = t ++ [(decode env.w).weight (vecN env.x zb (env.w 1).toNat) (vecN env.x rb (env.w 2).toNat)] := by
  rw [push_def, claimWeight_eq h2 hok _ _ hrb]

/-- The value the export `cb_batch_weight` pushes. -/
theorem batchWeight_pushes (h2 : Char2 F) (hok : wordsOk (Model env) = true) (t : List F) (K : UInt64)
    (hK : K.toNat < 2 ^ 24) :
    ClaimBatchC.Ops.push (H := Model env) t (ClaimBatchC.batchWeight K)
      = t ++ [(decode env.w).batchWeight (cx env (K * env.w 1)) (claimPoints env K.toNat)
          (vecN env.x (rhoAt env K) (env.w 2).toNat)] := by
  rw [push_def, batchWeight_eq h2 hok K hK]

theorem claimPoints_length (K : Nat) : ∀ z ∈ claimPoints env K, z.length = (decode env.w).bitVars := by
  intro z hz
  simp only [claimPoints, List.mem_map] at hz
  obtain ⟨j, -, rfl⟩ := hz
  rw [vecN_length]; rfl

/-- **What the verifier's final check multiplies by is `ClaimBatch.weightAt`** of the claims'
linear claims on the decoded layout, at the challenges in the point: so `claim_batch_sound` (as
`ClaimBatchSpec.shape_claim_batch_sound`, with `facts_wf (wordsOk_facts hok)` and
`claimPoints_length` for its shape hypotheses) is about the weight the compiled code computes. -/
theorem batchWeight_eq_weightAt' (h2 : Char2 F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : K.toNat < 2 ^ 24) (vs : List F) (hvs : vs.length = K.toNat) :
    (ClaimBatchC.batchWeight (H := Model env) K : F)
      = weightAt (cx env (K * env.w 1)) (((claimPoints env K.toNat).zip vs).map (decode env.w).linClaim)
          (vecN env.x (rhoAt env K) (env.w 2).toNat) := by
  rw [batchWeight_eq h2 hok K hK, ← batchWeight_eq_weightAt, List.map_fst_zip]
  simp [claimPoints, hvs]

end facts

end Dsig.Verifier.ClaimBatchCSound
