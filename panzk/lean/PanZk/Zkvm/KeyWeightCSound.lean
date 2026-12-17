import Dsig.Sheetpan.KeyWeightC
import PanZk.Zkvm.KeyWeight
import PanZk.Zkvm.LineFold

/-! # The compiled key weight against `KeyWeight`

`Dsig.Sheetpan.KeyWeightC` is the scalar code `dsig-sheetpan` links; its
operations act on handles. Here they act on `E` itself (`Model`): the field
operations, the constants of a `KeyWeight.Consts`, the coordinates of a
point and the words of an encoded key. The equality and monomial reads are
`KeyWeight.eqIdx` and `KeyWeight.mono` of the coordinates they name. Rust
serves them from tables (`dsig_field::poly::eq_table`, and the product
table of `key_weight.rs`); that the tables hold those values is outside
the proof, as the field operations are.

Each loop of `KeyWeightC` is the list fold of `KeyWeight` it was written
from (`loop_eq`, `sum_eq`, `sumIf_eq`, `prod_eq`), and each state of the
shifted-range recurrence is the entry of `KeyWeight.shiftedStep`
(`shState_eq`), so the compiled `shifted` is `KeyWeight.shifted` of the
padded vectors it reads (`shifted_eq`, for lengths below 64 and bases
whose sums stay below `2^64`), the compiled range sum is
`KeyWeight.rangeSum` (`rangeSum_eq`), the child-lane kernel is
`KeyWeight.child` (`child_eq`), the stride-four kernel is
`KeyWeight.stride4` (`stride4_eq`), and so the lane weight of every lane
reference is `KeyWeight.laneWeight` of the reference its words decode to
(`laneWeight_eq`, `decLane`).

The rest of the chain: `KeyWeightCDecode` (the decoded key `decKey` and
the small kernels), `KeyWeightCWord`, `KeyWeightCExt`, `KeyWeightCLink`,
`KeyWeightCTr` (each contribution), `KeyWeightCShape` (the shapes and
`KeySmall`), `KeyWeightCKey` (`point_eq`) and `KeyWeightCMain`
(`compiled_eq`: the three exports' bodies are `Key.draws`,
`Key.correction` and `Key.weight` of the decoded key at `Key.point`).
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-! ## Loops -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using loop.induct n f with
  | case1 i acc h ih =>
    rw [loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-! ## The model: the operations on `E` -/

/-- A point, the words of an encoded key and the constants. The point is the
    query coordinates followed by the three ladders. -/
structure Env where
  x : List E
  w : UInt64 → UInt64
  c : KeyWeight.Consts E
  gf0 : c.gf 0 = 0
  gf1 : c.gf 1 = 1

/-- Field elements of the model: `E`, with the operations of `env`. -/
abbrev Model (_ : Env) : Type := E

/-- Coordinates `b + u` for `u < n` (`sp_eq`, `sp_mono` read these), zero past the point. -/
def vec (x : List E) (b n : UInt64) : List E :=
  (List.range n.toNat).map fun u => x.getD (b + UInt64.ofNat u).toNat 0

instance instModel (env : Env) : Ops (Model env) where
  mul a b := (a * b : E)
  add a b := (a + b : E)
  gf w := env.c.gf w
  ext o := env.c.ext ⟨env.w o, env.w (o + 1), env.w (o + 2), env.w (o + 3), env.w (o + 4)⟩
  xFrob t := env.c.xFrob t.toNat
  yPow f k := env.c.yPow f.toNat k.toNat
  coord i := env.x.getD i.toNat 0
  eq b n i := KeyWeight.eqIdx (vec env.x b n) i.toNat
  mono b n i := KeyWeight.mono (vec env.x b n) n.toNat i.toNat
  word := env.w
  found _ _ _ _ _ _ _ _ := false
  cached _ _ _ _ _ _ _ _ := 0
  keep _ _ _ _ _ _ _ _ v := v

section model

variable {env : Env}

@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = ((a : E) + b : E) := rfl
@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = ((a : E) * b : E) := rfl
@[simp] theorem zero_def : (zero : Model env) = (0 : E) := env.gf0
@[simp] theorem one_def : (one : Model env) = (1 : E) := env.gf1
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.x.getD i.toNat 0 := rfl
@[simp] theorem eq_def (b n i : UInt64) :
    (Ops.eq b n i : Model env) = KeyWeight.eqIdx (vec env.x b n) i.toNat := rfl

/-- At the model nothing is kept (`found` is false), so a kept value is the computed one.
    That `key_weight.rs`'s table returns, under a key, the value kept under it in the same
    evaluation is outside the proof, as the field operations are; each key is its kernel's
    number and every argument the kernel reads (`KeyWeightC.memo`). -/
@[simp] theorem memo_def (k0 k1 k2 k3 k4 k5 k6 k7 : UInt64) (v : Unit → Model env) :
    memo (H := Model env) k0 k1 k2 k3 k4 k5 k6 k7 v = v () := rfl
theorem keptRangeSum_def (rb rn base count : UInt64) :
    keptRangeSum (H := Model env) rb rn base count = rangeSum rb rn base count := rfl
theorem keptShift_def (op jb jn hb hn : UInt64) :
    keptShift (H := Model env) op jb jn hb hn = shiftBilinear op jb jn hb hn := rfl
theorem keptBeta_def (frob hb hn : UInt64) :
    keptBeta (H := Model env) frob hb hn = tildeBeta frob hb hn := rfl
theorem keptGf_def (frob hb hn : UInt64) :
    keptGf (H := Model env) frob hb hn = tildeGf frob hb hn := rfl

theorem foldl_add {α : Type} (g : α → E) (xs : List α) (z : E) :
    xs.foldl (fun a k => a + g k) z = z + KeyWeight.sumMap xs g := by
  induction xs generalizing z with
  | nil => simp [KeyWeight.sumMap]; grind
  | cons a xs ih => simp only [List.foldl_cons, ih, KeyWeight.sumMap, List.foldr_cons]; grind

theorem foldl_mul {α : Type} (g : α → E) (xs : List α) (z : E) :
    xs.foldl (fun a k => a * g k) z = z * KeyWeight.prodMap xs g := by
  induction xs generalizing z with
  | nil => simp [KeyWeight.prodMap]; grind
  | cons a xs ih => simp only [List.foldl_cons, ih, KeyWeight.prodMap, List.foldr_cons]; grind

theorem sum_eq (n : UInt64) (f : UInt64 → Model env) :
    (sum (H := Model env) n f : E) = KeyWeight.sumMap (List.range n.toNat) fun k => (f (UInt64.ofNat k) : E) := by
  unfold sum; rw [loop_eq]
  simp only [add_def, zero_def]
  rw [foldl_add (fun k => (f (UInt64.ofNat k) : E))]; grind

theorem sumIf_eq (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → Model env) :
    (sumIf (H := Model env) n p f : E) = KeyWeight.sumMap (List.range n.toNat)
      fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : E) else 0 := by
  unfold sumIf; rw [loop_eq]
  simp only [add_def, zero_def]
  have : ∀ (xs : List Nat) (z : E), xs.foldl (fun a k => if p (UInt64.ofNat k) then
      (a + (f (UInt64.ofNat k) : E) : E) else a) z =
      z + KeyWeight.sumMap xs fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : E) else 0 := by
    intro xs; induction xs with
    | nil => intro z; simp [KeyWeight.sumMap]; grind
    | cons a xs ih =>
      intro z; simp only [List.foldl_cons, KeyWeight.sumMap, List.foldr_cons]
      split <;> rw [ih] <;> simp only [KeyWeight.sumMap] <;> grind
  rw [this]; grind

theorem prod_eq (n : UInt64) (f : UInt64 → Model env) :
    (prod (H := Model env) n f : E) = KeyWeight.prodMap (List.range n.toNat) fun k => (f (UInt64.ofNat k) : E) := by
  unfold prod; rw [loop_eq]
  simp only [mul_def, one_def]
  rw [foldl_mul (fun k => (f (UInt64.ofNat k) : E))]; grind

/-! ## The equality kernels -/

theorem sum16 (g : Nat → E) :
    KeyWeight.sumMap (List.range 16) g =
      KeyWeight.sumMap (List.range 8) fun s => KeyWeight.sumMap [false, true] fun xb => g (2 * s + xb.toNat) := by
  simp [KeyWeight.sumMap, List.range, List.range.loop]; grind

theorem sum8 (g : Nat → E) :
    KeyWeight.sumMap (List.range 8) g =
      KeyWeight.sumMap (List.range 4) fun s => KeyWeight.sumMap [false, true] fun xb => g (2 * s + xb.toNat) := by
  simp [KeyWeight.sumMap, List.range, List.range.loop]; grind

theorem sumMap_congr {α : Type} (xs : List α) (f g : α → E) (h : ∀ a ∈ xs, f a = g a) :
    KeyWeight.sumMap xs f = KeyWeight.sumMap xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [KeyWeight.sumMap, List.foldr_cons] at *
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem ofNat_beq (a : UInt64) (t : Nat) (ht : t < 2 ^ 64) : (a == UInt64.ofNat t) = (a.toNat == t) := by
  by_cases h : a.toNat = t
  · subst h
    have : UInt64.ofNat a.toNat = a := UInt64.ofNat_toNat
    rw [this]; simp
  · have : a ≠ UInt64.ofNat t := fun e => h (by rw [e]; exact UInt64.toNat_ofNat_of_lt' ht)
    rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]

/-- The transitions of `eq_shifted_range`, as `KeyWeight.shiftedStep` computes them. -/
theorem shNext_toNat : ∀ s < 8, ∀ xb d lo hi full : Bool,
    (shNext (UInt64.ofNat (2 * s + xb.toNat)) d lo hi full).toNat =
      (4 * ((xb.toNat + d.toNat + (s / 4 % 2 == 1).toNat) / 2) +
        2 * (if xb && !lo then true else if !xb && lo then false else s / 2 % 2 == 1).toNat +
        (if full then true else if !xb && hi then true else if xb && !hi then false else s % 2 == 1).toNat) := by
  decide

theorem shSum_odd : ∀ s < 8, ∀ xb d : Bool,
    (shSum (UInt64.ofNat (2 * s + xb.toNat)) d % 2 == 1) =
      ((xb.toNat + d.toNat + (s / 4 % 2 == 1).toNat) % 2 == 1) := by
  decide

theorem k_parts : ∀ s < 8, ∀ xb : Bool,
    (UInt64.ofNat (2 * s + xb.toNat) % 2 == 1) = xb ∧ UInt64.ofNat (2 * s + xb.toNat) / 2 = UInt64.ofNat s := by
  decide

theorem sel8_eq (s : Nat) (hs : s < 8) (d0 d1 d2 d3 d4 d5 d6 d7 : Model env) :
    sel8 (UInt64.ofNat s) d0 d1 d2 d3 d4 d5 d6 d7 = KeyWeight.at8 [d0, d1, d2, d3, d4, d5, d6, d7] s := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shState_eq (t : Nat) (ht : t < 8) (p00 p01 p10 p11 : Model env) (d lo hi full : Bool)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Model env) :
    (shState (H := Model env) (UInt64.ofNat t) p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7 : E) =
      (KeyWeight.shiftedStep [d0, d1, d2, d3, d4, d5, d6, d7]
        (fun xb yb => pick xb yb p00 p01 p10 p11) d lo hi full).getD t 0 := by
  unfold shState
  rw [sumIf_eq, show (16 : UInt64).toNat = 16 from rfl, sum16]
  simp only [KeyWeight.shiftedStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ht, Option.map_some, Option.getD_some]
  apply sumMap_congr
  intro s hs
  have hs : s < 8 := List.mem_range.1 hs
  apply sumMap_congr
  intro xb _
  have h1 := shNext_toNat s hs xb d lo hi full
  have h2 := shSum_odd s hs xb d
  obtain ⟨h3, h4⟩ := k_parts s hs xb
  rw [ofNat_beq _ _ (by omega), h1, h3, h4, h2, sel8_eq s hs]; rfl

/-- `n` entries, the first `l` of them the coordinates from `b`, the rest zero. -/
def pv (x : List E) (b l n : UInt64) : List E :=
  (List.range n.toNat).map fun u => if u < l.toNat then x.getD (b + UInt64.ofNat u).toNat 0 else 0

@[simp] theorem pv_length (x : List E) (b l n : UInt64) : (pv x b l n).length = n.toNat := by
  simp [pv]

theorem vat_eq (b l u : UInt64) :
    (vat (H := Model env) b l u : E) = if u.toNat < l.toNat then env.x.getD (b + u).toNat 0 else 0 := by
  unfold vat
  simp only [UInt64.lt_iff_toNat_lt]
  split
  · rfl
  · exact env.gf0

theorem pv_drop (b l n u : UInt64) (hu : u.toNat < n.toNat) :
    (pv env.x b l n).drop u.toNat = (vat (H := Model env) b l u : E) :: (pv env.x b l n).drop (u.toNat + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; exact hu)]
  congr 1
  simp [pv, vat_eq]

theorem testBit_eq (m n : Nat) : m.testBit n = (m >>> n % 2 == 1) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two]; cases Nat.mod_two_eq_zero_or_one (m >>> n) <;> simp_all

theorem bit_eq (x u : UInt64) : bit x u = x.toNat.testBit u.toNat := by
  unfold bit
  by_cases h : u < 64
  · have hu : u.toNat < 64 := by have := UInt64.lt_iff_toNat_lt.1 h; exact this
    have e1 : (x >>> u &&& 1).toNat = x.toNat >>> u.toNat % 2 := by
      simp [UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.and_one_is_mod, Nat.mod_eq_of_lt hu]
    rw [testBit_eq]
    simp only [h, decide_true, Bool.true_and]
    rw [← e1]
    exact ofNat_beq (x >>> u &&& 1) 1 (by decide)
  · have hu : 64 ≤ u.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; have e : (64 : UInt64).toNat = 64 := rfl; omega
    simp only [h, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) hu))).symm

theorem eqBit_eq (y : Model env) (b : Bool) :
    (eqBit (H := Model env) y b : E) = KeyWeight.eqBit (y : E) b := by
  cases b <;> simp [eqBit, KeyWeight.eqBit]

theorem list8 (L : List E) (h : L.length = 8) :
    L = [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0, L.getD 5 0, L.getD 6 0, L.getD 7 0] := by
  match L, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => rfl

theorem shiftedStep_length (dp : List E) (p : Bool → Bool → E) (d lo hi full : Bool) :
    (KeyWeight.shiftedStep dp p d lo hi full).length = 8 := by
  simp [KeyWeight.shiftedStep]

theorem shStep_list (p00 p01 p10 p11 : Model env) (d lo hi full : Bool) (d0 d1 d2 d3 d4 d5 d6 d7 : Model env) :
    KeyWeight.shiftedStep [d0, d1, d2, d3, d4, d5, d6, d7] (fun xb yb => pick xb yb p00 p01 p10 p11) d lo hi full =
      [(shState (H := Model env) 0 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7 : E),
        shState (H := Model env) 1 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7,
        shState (H := Model env) 2 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7,
        shState (H := Model env) 3 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7,
        shState (H := Model env) 4 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7,
        shState (H := Model env) 5 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7,
        shState (H := Model env) 6 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7,
        shState (H := Model env) 7 p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7] := by
  rw [list8 _ (shiftedStep_length _ _ _ _ _ _)]
  simp only [← shState_eq _ (by decide : (0 : Nat) < 8), ← shState_eq _ (by decide : (1 : Nat) < 8),
    ← shState_eq _ (by decide : (2 : Nat) < 8), ← shState_eq _ (by decide : (3 : Nat) < 8),
    ← shState_eq _ (by decide : (4 : Nat) < 8), ← shState_eq _ (by decide : (5 : Nat) < 8),
    ← shState_eq _ (by decide : (6 : Nat) < 8), ← shState_eq _ (by decide : (7 : Nat) < 8)]
  rfl

theorem pick_eq (ru hu : Model env) :
    (fun xb yb => pick xb yb (Ops.mul (eqBit ru false) (eqBit hu false)) (Ops.mul (eqBit ru false) (eqBit hu true))
        (Ops.mul (eqBit ru true) (eqBit hu false)) (Ops.mul (eqBit ru true) (eqBit hu true)) : Bool → Bool → Model env) =
      fun xb yb => KeyWeight.eqBit (ru : E) xb * KeyWeight.eqBit (hu : E) yb := by
  funext xb yb
  cases xb <;> cases yb <;> simp only [pick, mul_def, eqBit_eq] <;> rfl

theorem toNat_succ {u n : UInt64} (h : u < n) : (u + 1).toNat = u.toNat + 1 := by
  have h' : u.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

/-- `shRun` from bit `u` is `KeyWeight.shiftedRun` on the rest of the two vectors. -/
theorem shRun_eq (rb rl rn hb hl hn steps delta lo hi : UInt64) (full : Bool)
    (hst : steps.toNat = min rn.toNat hn.toNat) (u : UInt64) (d0 d1 d2 d3 d4 d5 d6 d7 : Model env) :
    (shRun (H := Model env) rb rl hb hl steps delta lo hi full u d0 d1 d2 d3 d4 d5 d6 d7 : E) =
      KeyWeight.at8 (KeyWeight.shiftedRun delta.toNat lo.toNat hi.toNat full u.toNat
          ((pv env.x rb rl rn).drop u.toNat) ((pv env.x hb hl hn).drop u.toNat)
          [d0, d1, d2, d3, d4, d5, d6, d7]) 3 +
        KeyWeight.at8 (KeyWeight.shiftedRun delta.toNat lo.toNat hi.toNat full u.toNat
          ((pv env.x rb rl rn).drop u.toNat) ((pv env.x hb hl hn).drop u.toNat)
          [d0, d1, d2, d3, d4, d5, d6, d7]) 7 := by
  induction u, d0, d1, d2, d3, d4, d5, d6, d7 using @shRun.induct (Model env) (instModel env) rb rl hb hl steps delta lo hi full with
  | case1 u d0 d1 d2 d3 d4 d5 d6 d7 h ru hu p00 p01 p10 p11 db lb hb' ih =>
    rw [shRun, dite_eq_left_of_eq_true (eq_true h)]
    have hu' : u.toNat < steps.toNat := UInt64.lt_iff_toNat_lt.1 h
    dsimp only
    simp only [ru, hu, p00, p01, p10, p11, db, lb, hb'] at ih
    refine Eq.trans ih ?_
    rw [toNat_succ h, pv_drop rb rl rn u (by omega), pv_drop hb hl hn u (by omega)]
    simp only [KeyWeight.shiftedRun]
    rw [← pick_eq, shStep_list, bit_eq, bit_eq, bit_eq]
  | case2 u d0 d1 d2 d3 d4 d5 d6 d7 h =>
    rw [shRun, dite_eq_right_of_eq_false (eq_false h)]
    have hu' : steps.toNat ≤ u.toNat := by have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    have : (pv env.x rb rl rn).drop u.toNat = [] ∨ (pv env.x hb hl hn).drop u.toNat = [] := by
      rcases Nat.le_total rn.toNat hn.toNat with e | e
      · left; apply List.drop_eq_nil_of_le; simp; omega
      · right; apply List.drop_eq_nil_of_le; simp; omega
    rcases this with e | e <;> rw [e] <;> simp [KeyWeight.shiftedRun, KeyWeight.at8] <;> rfl

theorem pow2_toNat (l : UInt64) (hl : l.toNat < 64) : (pow2 l).toNat = 2 ^ l.toNat := by
  unfold pow2
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hl]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hl

theorem beq_toNat (a b : UInt64) : (a == b) = (a.toNat == b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.1 e)
    rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 this]

theorem prodMap_congr {α : Type} (xs : List α) (f g : α → E) (h : ∀ a ∈ xs, f a = g a) :
    KeyWeight.prodMap xs f = KeyWeight.prodMap xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [KeyWeight.prodMap, List.foldr_cons] at *
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eqPair_eq (xs ys : List E) :
    KeyWeight.eqPair xs ys =
      KeyWeight.prodMap (List.range (min xs.length ys.length)) fun u => 1 + xs.getD u 0 + ys.getD u 0 := by
  induction xs generalizing ys with
  | nil => simp [KeyWeight.eqPair, KeyWeight.prodMap]
  | cons x xs ih =>
    cases ys with
    | nil => simp [KeyWeight.eqPair, KeyWeight.prodMap]
    | cons y ys =>
      rw [KeyWeight.eqPair, ih, show min (x :: xs).length (y :: ys).length = min xs.length ys.length + 1 by
        simp [Nat.min_def]; split <;> omega, List.range_succ_eq_map]
      simp [KeyWeight.prodMap, List.foldr_map]

theorem pv_getD (b l n : UInt64) (k : Nat) (hk : k < n.toNat) :
    (pv env.x b l n).getD k 0 = (vat (H := Model env) b l (UInt64.ofNat k) : E) := by
  have hk' : k < 2 ^ 64 := Nat.lt_trans hk n.toNat_lt
  simp [pv, hk, vat_eq, UInt64.toNat_ofNat_of_lt' hk']

theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  by_cases h : a ≤ b
  · simp only [h, ite_true, Nat.min_eq_left (UInt64.le_iff_toNat_le.1 h)]
  · have h' := mt UInt64.le_iff_toNat_le.2 h
    simp only [h, ite_false, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le h'))]

theorem eqPair_eq' (rb rl rn hb hl hn : UInt64) :
    (eqPair (H := Model env) rb rl rn hb hl hn : E) = KeyWeight.eqPair (pv env.x rb rl rn) (pv env.x hb hl hn) := by
  unfold eqPair
  rw [prod_eq, eqPair_eq]
  simp only [pv_length, min_toNat]
  apply prodMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  rw [pv_getD rb rl rn k (by omega), pv_getD hb hl hn k (by omega)]
  simp only [add_def, one_def]

theorem ini_list (c : Prop) [Decidable c] :
    [(ini (H := Model env) (if c then 3 else 2) 0 : E), ini (if c then 3 else 2) 1,
      ini (if c then 3 else 2) 2, ini (if c then 3 else 2) 3, ini (if c then 3 else 2) 4,
      ini (if c then 3 else 2) 5, ini (if c then 3 else 2) 6, ini (if c then 3 else 2) 7] =
      (List.range 8).map fun s => if s == 2 + (decide c).toNat then (1 : E) else 0 := by
  by_cases h : c <;> simp [h, ini, List.range, List.range.loop]

theorem add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)

theorem shifted_eq (rb rl rn hb hl hn baseR baseRho count : UInt64)
    (hrn : rn.toNat < 64) (hR : baseR.toNat + count.toNat < 2 ^ 64)
    (hRho : baseRho.toNat + 2 ^ rn.toNat < 2 ^ 64) :
    (shifted (H := Model env) rb rl rn hb hl hn baseR baseRho count : E) =
      KeyWeight.shifted (pv env.x rb rl rn) (pv env.x hb hl hn) baseR.toNat baseRho.toNat count.toNat := by
  have hp := pow2_toNat rn hrn
  unfold shifted KeyWeight.shifted
  simp only [pv_length, beq_toNat, hp, UInt64.toNat_zero, Bool.and_eq_true, beq_iff_eq]
  by_cases h0 : count.toNat = 0
  · simp [h0]
  by_cases h1 : rn.toNat = 0
  · simp [h0, h1]
  by_cases h2 : baseR.toNat = 0 ∧ baseRho.toNat = 0 ∧ count.toNat = 2 ^ rn.toNat
  · have hz : (2 : Nat) ^ rn.toNat ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    simp only [h1, h2, hz, ite_false, ite_true, and_self]
    exact eqPair_eq' rb rl rn hb hl hn
  · simp only [h0, h1, h2, ite_false]
    have hmod : (baseR % pow2 rn).toNat = baseR.toNat % 2 ^ rn.toNat := by
      rw [UInt64.toNat_mod, hp]
    have hpos : 0 < 2 ^ rn.toNat := Nat.two_pow_pos _
    have hlt : baseR.toNat % 2 ^ rn.toNat < 2 ^ rn.toNat := Nat.mod_lt _ hpos
    have hd : ((baseRho + pow2 rn - baseR % pow2 rn) % pow2 rn).toNat =
        (baseRho.toNat + 2 ^ rn.toNat - baseR.toNat % 2 ^ rn.toNat) % 2 ^ rn.toNat := by
      have ha : (baseRho + pow2 rn).toNat = baseRho.toNat + 2 ^ rn.toNat := by rw [add_toNat] <;> omega
      rw [UInt64.toNat_mod, sub_toNat, ha, hp, hmod] <;> omega
    have he : (baseR + count).toNat = baseR.toNat + count.toNat := add_toNat hR
    rw [shRun_eq rb rl rn hb hl hn _ _ _ _ _ (min_toNat rn hn), ini_list]
    simp only [hd, he, UInt64.toNat_zero, List.drop_zero]
    have h2' : ¬((baseR.toNat = 0 ∧ baseRho.toNat = 0) ∧ count.toNat = 2 ^ rn.toNat) :=
      fun ⟨⟨a, b⟩, c⟩ => h2 ⟨a, b, c⟩
    simp only [h2', ite_false]
    have hb : (baseR.toNat + count.toNat == 2 ^ rn.toNat) = decide (baseR.toNat + count.toNat = 2 ^ rn.toNat) := by
      by_cases e : baseR.toNat + count.toNat = 2 ^ rn.toNat <;> simp [e]
    simp only [hb, beq_iff_eq]

/-! ### The range sum -/

theorem rgNext_toNat : ∀ s < 4, ∀ xb lo hi full : Bool,
    (rgNext (UInt64.ofNat (2 * s + xb.toNat)) lo hi full).toNat =
      2 * (if xb && !lo then true else if !xb && lo then false else s / 2 % 2 == 1).toNat +
        (if full then true else if !xb && hi then true else if xb && !hi then false else s % 2 == 1).toNat := by
  decide

theorem k_parts4 : ∀ s < 4, ∀ xb : Bool,
    (UInt64.ofNat (2 * s + xb.toNat) % 2 == 1) = xb ∧ UInt64.ofNat (2 * s + xb.toNat) / 2 = UInt64.ofNat s := by
  decide

theorem sel4_eq (s : Nat) (hs : s < 4) (d0 d1 d2 d3 : Model env) :
    sel4 (UInt64.ofNat s) d0 d1 d2 d3 = KeyWeight.at8 [d0, d1, d2, d3] s := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem rgState_eq (t : Nat) (ht : t < 4) (ru : Model env) (lo hi full : Bool) (d0 d1 d2 d3 : Model env) :
    (rgState (H := Model env) (UInt64.ofNat t) (eqBit ru false) (eqBit ru true) lo hi full d0 d1 d2 d3 : E) =
      (KeyWeight.rangeStep [d0, d1, d2, d3] (ru : E) lo hi full).getD t 0 := by
  unfold rgState
  rw [sumIf_eq, show (8 : UInt64).toNat = 8 from rfl, sum8]
  simp only [KeyWeight.rangeStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ht, Option.map_some, Option.getD_some]
  apply sumMap_congr
  intro s hs
  have hs : s < 4 := List.mem_range.1 hs
  apply sumMap_congr
  intro xb _
  obtain ⟨h3, h4⟩ := k_parts4 s hs xb
  rw [ofNat_beq _ _ (by omega), rgNext_toNat s hs xb lo hi full, h3, h4, sel4_eq s hs]
  cases xb <;> simp only [Bool.false_eq_true, ite_false, ite_true, mul_def, eqBit_eq] <;> rfl

theorem rgStep_list (ru : Model env) (lo hi full : Bool) (d0 d1 d2 d3 : Model env) :
    KeyWeight.rangeStep [d0, d1, d2, d3] (ru : E) lo hi full =
      [(rgState (H := Model env) 0 (eqBit ru false) (eqBit ru true) lo hi full d0 d1 d2 d3 : E),
        rgState (H := Model env) 1 (eqBit ru false) (eqBit ru true) lo hi full d0 d1 d2 d3,
        rgState (H := Model env) 2 (eqBit ru false) (eqBit ru true) lo hi full d0 d1 d2 d3,
        rgState (H := Model env) 3 (eqBit ru false) (eqBit ru true) lo hi full d0 d1 d2 d3] := by
  have hl : (KeyWeight.rangeStep [d0, d1, d2, d3] (ru : E) lo hi full).length = 4 := by
    simp [KeyWeight.rangeStep]
  have e : ∀ L : List E, L.length = 4 → L = [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0] := by
    intro L h; match L, h with | [a0, a1, a2, a3], _ => rfl
  rw [e _ hl]
  simp only [← rgState_eq _ (by decide : (0 : Nat) < 4), ← rgState_eq _ (by decide : (1 : Nat) < 4),
    ← rgState_eq _ (by decide : (2 : Nat) < 4), ← rgState_eq _ (by decide : (3 : Nat) < 4)]
  rfl

theorem coord_drop (b n u : UInt64) (hu : u.toNat < n.toNat) :
    (pv env.x b n n).drop u.toNat = (Ops.coord (b + u) : Model env) :: (pv env.x b n n).drop (u.toNat + 1) := by
  rw [pv_drop b n n u hu, vat_eq]; simp only [hu, ite_true]; rfl

/-- `rgRun` from bit `u` is `KeyWeight.rangeRun` on the rest of the vector. -/
theorem rgRun_eq (rb rn lo hi : UInt64) (full : Bool) (u : UInt64) (d0 d1 d2 d3 : Model env) :
    (rgRun (H := Model env) rb rn lo hi full u d0 d1 d2 d3 : E) =
      KeyWeight.at8 (KeyWeight.rangeRun lo.toNat hi.toNat full u.toNat
        ((pv env.x rb rn rn).drop u.toNat) [d0, d1, d2, d3]) 3 := by
  induction u, d0, d1, d2, d3 using @rgRun.induct (Model env) (instModel env) rb rn lo hi full with
  | case1 u d0 d1 d2 d3 h ru e0 e1 lb hb ih =>
    rw [rgRun, dite_eq_left_of_eq_true (eq_true h)]
    have hu : u.toNat < rn.toNat := UInt64.lt_iff_toNat_lt.1 h
    dsimp only
    simp only [ru, e0, e1, lb, hb] at ih
    refine Eq.trans ih ?_
    rw [toNat_succ h, coord_drop rb rn u hu]
    simp only [KeyWeight.rangeRun]
    rw [rgStep_list, bit_eq, bit_eq]
  | case2 u d0 d1 d2 d3 h =>
    rw [rgRun, dite_eq_right_of_eq_false (eq_false h)]
    have hu : rn.toNat ≤ u.toNat := by have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp [KeyWeight.rangeRun, KeyWeight.at8]

theorem ini_list4 (c : Prop) [Decidable c] :
    [(ini (H := Model env) (if c then 3 else 2) 0 : E), ini (if c then 3 else 2) 1,
      ini (if c then 3 else 2) 2, ini (if c then 3 else 2) 3] =
      (List.range 4).map fun s => if s == 2 + (decide c).toNat then (1 : E) else 0 := by
  by_cases h : c <;> simp [h, ini, List.range, List.range.loop]

/-- The compiled range sum is `KeyWeight.rangeSum` of the vector it reads. -/
theorem rangeSum_eq (rb rn base count : UInt64) (hrn : rn.toNat < 64)
    (hR : base.toNat + count.toNat < 2 ^ 64) :
    (rangeSum (H := Model env) rb rn base count : E) =
      KeyWeight.rangeSum (pv env.x rb rn rn) base.toNat count.toNat := by
  have hp := pow2_toNat rn hrn
  unfold rangeSum KeyWeight.rangeSum
  simp only [pv_length, beq_toNat, hp, UInt64.toNat_zero, Bool.and_eq_true, beq_iff_eq]
  by_cases h0 : count.toNat = 0
  · simp [h0]
  by_cases h2 : base.toNat = 0 ∧ count.toNat = 2 ^ rn.toNat
  · have hz : (2 : Nat) ^ rn.toNat ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    simp only [h2, hz, ite_false, ite_true, and_self]
    exact env.gf1
  · simp only [h0, h2, ite_false]
    have he : (base + count).toNat = base.toNat + count.toNat := add_toNat hR
    rw [rgRun_eq, ini_list4]
    simp only [he, UInt64.toNat_zero, List.drop_zero]
    have hb : (base.toNat + count.toNat == 2 ^ rn.toNat) = decide (base.toNat + count.toNat = 2 ^ rn.toNat) := by
      by_cases e : base.toNat + count.toNat = 2 ^ rn.toNat <;> simp [e]
    simp only [hb, beq_iff_eq]

/-! ### Child and stride-four lanes -/

theorem sub0_toNat (n k : UInt64) : (sub0 n k).toNat = n.toNat - k.toNat := by
  unfold sub0
  by_cases h : k ≤ n
  · simp only [h, ite_true]; exact sub_toNat (UInt64.le_iff_toNat_le.1 h)
  · have := mt UInt64.le_iff_toNat_le.2 h
    simp only [h, ite_false, UInt64.toNat_zero]; omega

theorem pv_take (b n k : UInt64) (hk : k.toNat ≤ n.toNat) :
    (pv env.x b n n).take k.toNat = pv env.x b k k := by
  simp only [pv, ← List.map_take, List.take_range, Nat.min_eq_left hk]
  apply List.map_congr_left
  intro u hu
  have hu := List.mem_range.1 hu
  simp [hu, show u < n.toNat by omega]

theorem pv_drop_one (b n : UInt64) (hn : n.toNat < 2 ^ 63) :
    (pv env.x b n n).drop 1 = pv env.x (b + 1) (sub0 n 1) (sub0 n 1) := by
  apply List.ext_getElem
  · simp [sub0_toNat]
  · intro u h1 h2
    simp only [List.getElem_drop, pv, List.getElem_map, List.getElem_range]
    simp only [pv_length, sub0_toNat, List.length_drop] at h1 h2
    have hu : u < 2 ^ 64 := by omega
    have hu1 : 1 + u < 2 ^ 64 := by omega
    simp only [show 1 + u < n.toNat by omega, show u < (sub0 n 1).toNat by rw [sub0_toNat]; omega, ite_true]
    congr 2
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hu1, UInt64.toNat_ofNat_of_lt' hu]
    simp; omega

theorem max_toNat (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  rw [UInt64.max_def]
  by_cases h : a ≤ b
  · simp only [h, ite_true, Nat.max_eq_right (UInt64.le_iff_toNat_le.1 h)]
  · have h' := mt UInt64.le_iff_toNat_le.2 h
    simp only [h, ite_false, Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le h'))]

theorem pv_getD_full (b n k : UInt64) :
    (pv env.x b n n).getD k.toNat 0 = (vat (H := Model env) b n k : E) := by
  by_cases hk : k.toNat < n.toNat
  · rw [pv_getD b n n k.toNat hk, UInt64.ofNat_toNat]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), vat_eq]; simp [hk]

/-- `shifted_eq` with every argument below `2^32` and lengths below 32. -/
theorem shifted_eq' (rb rl rn hb hl hn baseR baseRho count : UInt64) (hrn : rn.toNat < 32)
    (hR : baseR.toNat < 2 ^ 32) (hRho : baseRho.toNat < 2 ^ 32) (hC : count.toNat < 2 ^ 32) :
    (shifted (H := Model env) rb rl rn hb hl hn baseR baseRho count : E) =
      KeyWeight.shifted (pv env.x rb rl rn) (pv env.x hb hl hn) baseR.toNat baseRho.toNat count.toNat := by
  have : 2 ^ rn.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  exact shifted_eq _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

/-- The compiled child-lane kernel is `KeyWeight.child` of the vectors it reads. -/
theorem child_eq (rb rn hb hn baseR baseRho count : UInt64) (hrn : rn.toNat < 32)
    (hhn : hn.toNat < 2 ^ 32) (hR : baseR.toNat < 2 ^ 32) (hC : count.toNat < 2 ^ 32)
    (hRho : baseRho.toNat < 2 ^ 32) :
    (child (H := Model env) rb rn hb hn baseR baseRho count : E) =
      KeyWeight.child (pv env.x rb rn rn) (pv env.x hb hn hn) baseR.toNat baseRho.toNat count.toNat := by
  unfold child KeyWeight.child
  simp only [pv_length, beq_toNat, UInt64.toNat_zero]
  by_cases h0 : count.toNat = 0
  · simp [h0]
  simp only [h0, beq_iff_eq, ite_false]
  have hlo : (sub0 rn 1).toNat = rn.toNat - 1 := by rw [sub0_toNat]; rfl
  have hp : (pow2 (sub0 rn 1)).toNat = 2 ^ (rn.toNat - 1) := by rw [pow2_toNat _ (by omega), hlo]
  have hpl : 2 ^ (rn.toNat - 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have he : (baseR + count).toNat = baseR.toNat + count.toNat := add_toNat (by omega)
  have hr0 : (pv env.x hb hn hn).getD 0 0 = (vat (H := Model env) hb hn 0 : E) := pv_getD_full hb hn 0
  have htop : (pv env.x rb rn rn).getD (rn.toNat - 1) 0 = (vat (H := Model env) rb rn (sub0 rn 1) : E) := by
    rw [← hlo]; exact pv_getD_full rb rn (sub0 rn 1)
  have hrlo : (pv env.x rb rn rn).take (rn.toNat - 1) = pv env.x rb (sub0 rn 1) (sub0 rn 1) := by
    rw [← hlo]; exact pv_take rb rn (sub0 rn 1) (by omega)
  have hd1 : (pv env.x hb hn hn).drop 1 = pv env.x (hb + 1) (sub0 hn 1) (sub0 hn 1) := pv_drop_one hb hn (by omega)
  have hm2 : (baseRho % 2).toNat = baseRho.toNat % 2 := UInt64.toNat_mod _ _
  have hd2 : (baseRho / 2).toNat = baseRho.toNat / 2 := UInt64.toNat_div _ _
  rw [hr0, htop, hrlo, hd1]
  simp only [UInt64.lt_iff_toNat_lt, hp, he]
  congr 1
  · split
    · rename_i hlt
      have a1 : (min (baseR + count) (pow2 (sub0 rn 1)) - baseR).toNat =
          min (baseR.toNat + count.toNat) (2 ^ (rn.toNat - 1)) - baseR.toNat := by
        rw [sub_toNat (by rw [min_toNat, he, hp]; omega), min_toNat, he, hp]
      rw [shifted_eq' _ _ _ _ _ _ _ _ _ (by rw [hlo]; omega) hR (by rw [hd2]; omega) (by rw [a1]; omega),
        a1, hd2, mul_def, mul_def, add_def, one_def, eqBit_eq, hm2]
      rfl
    · exact env.gf0
  · split
    · rename_i hgt
      have hmx : (max baseR (pow2 (sub0 rn 1))).toNat = max baseR.toNat (2 ^ (rn.toNat - 1)) := by
        rw [max_toNat, hp]
      have a1 : (max baseR (pow2 (sub0 rn 1)) - pow2 (sub0 rn 1)).toNat =
          max baseR.toNat (2 ^ (rn.toNat - 1)) - 2 ^ (rn.toNat - 1) := by
        rw [sub_toNat (by rw [hmx, hp]; omega), hmx, hp]
      have a2 : (baseRho / 2 + (max baseR (pow2 (sub0 rn 1)) - baseR)).toNat =
          baseRho.toNat / 2 + (max baseR.toNat (2 ^ (rn.toNat - 1)) - baseR.toNat) := by
        rw [add_toNat (by rw [hd2, sub_toNat (by rw [hmx]; omega), hmx]; omega), hd2,
          sub_toNat (by rw [hmx]; omega), hmx]
      have a3 : (baseR + count - max baseR (pow2 (sub0 rn 1))).toNat =
          baseR.toNat + count.toNat - max baseR.toNat (2 ^ (rn.toNat - 1)) := by
        rw [sub_toNat (by rw [hmx, he]; omega), hmx, he]
      rw [shifted_eq' _ _ _ _ _ _ _ _ _ (by rw [hlo]; omega) (by rw [a1]; omega) (by rw [a2]; omega)
        (by rw [a3]; omega), a1, a2, a3, mul_def, mul_def, eqBit_eq, hm2]
      rfl
    · exact env.gf0

theorem pv_drop_k (b n k : UInt64) (hn : n.toNat < 2 ^ 63) (hk : k.toNat < 2 ^ 63) :
    (pv env.x b n n).drop k.toNat = pv env.x (b + k) (sub0 n k) (sub0 n k) := by
  apply List.ext_getElem
  · simp [sub0_toNat]
  · intro u h1 h2
    simp only [List.getElem_drop, pv, List.getElem_map, List.getElem_range]
    simp only [pv_length, sub0_toNat, List.length_drop] at h1 h2
    have hu : u < 2 ^ 64 := by omega
    have hu1 : k.toNat + u < 2 ^ 64 := by omega
    simp only [show k.toNat + u < n.toNat by omega, show u < (sub0 n k).toNat by rw [sub0_toNat]; omega, ite_true]
    congr 2
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hu1, UInt64.toNat_ofNat_of_lt' hu]
    omega

theorem vec_pv (b n : UInt64) : vec env.x b n = pv env.x b n n := by
  simp only [vec, pv]
  apply List.map_congr_left
  intro u hu; simp [List.mem_range.1 hu]

theorem eqIdx_def (b n i : UInt64) :
    (eqIdx (H := Model env) b n i : E) = KeyWeight.eqIdx (pv env.x b n n) i.toNat := by
  unfold eqIdx; rw [eq_def, vec_pv]

/-- The compiled stride-four kernel is `KeyWeight.stride4` of the vectors it reads. -/
theorem stride4_eq (rb rn hb hn baseR baseRho count : UInt64) (hrn : rn.toNat < 32)
    (hhn : hn.toNat < 2 ^ 32) (hR : baseR.toNat < 2 ^ 32) (hC : count.toNat < 2 ^ 32)
    (hRho : baseRho.toNat < 2 ^ 32) :
    (stride4 (H := Model env) rb rn hb hn baseR baseRho count : E) =
      KeyWeight.stride4 (pv env.x rb rn rn) (pv env.x hb hn hn) baseR.toNat baseRho.toNat count.toNat := by
  unfold stride4 KeyWeight.stride4
  simp only [pv_length, beq_toNat, UInt64.toNat_zero]
  by_cases h0 : count.toNat = 0
  · simp [h0]
  simp only [h0, beq_iff_eq, ite_false]
  have hlo : (sub0 rn 2).toNat = rn.toNat - 2 := by rw [sub0_toNat]; rfl
  have hq : (pow2 (sub0 rn 2)).toNat = 2 ^ (rn.toNat - 2) := by rw [pow2_toNat _ (by omega), hlo]
  have hql : 2 ^ (rn.toNat - 2) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have he : (baseR + count).toNat = baseR.toNat + count.toNat := add_toNat (by omega)
  have hm4 : (baseRho % 4).toNat = baseRho.toNat % 4 := UInt64.toNat_mod _ _
  have hd4 : (baseRho / 4).toNat = baseRho.toNat / 4 := UInt64.toNat_div _ _
  have hmin2 : (min 2 hn).toNat = min 2 hn.toNat := by rw [min_toNat]; rfl
  have hlo2 : (pv env.x hb hn hn).take 2 = pv env.x hb (min 2 hn) (min 2 hn) := by
    rw [← vec_pv]
    apply List.ext_getElem
    · simp [vec, hmin2]
    · intro u h1 h2
      simp only [List.getElem_take, vec, pv, List.getElem_map, List.getElem_range]
      simp only [List.length_take, pv_length, vec, List.length_map, List.length_range, hmin2] at h1 h2
      simp only [ite_true, show u < (min 2 hn).toNat by rw [hmin2]; omega]
  have hdr : (pv env.x rb rn rn).drop (rn.toNat - 2) = pv env.x (rb + sub0 rn 2) (sub0 rn (sub0 rn 2)) (sub0 rn (sub0 rn 2)) := by
    rw [← hlo]; exact pv_drop_k rb rn (sub0 rn 2) (by omega) (by omega)
  have htk : (pv env.x rb rn rn).take (rn.toNat - 2) = pv env.x rb (sub0 rn 2) (sub0 rn 2) := by
    rw [← hlo]; exact pv_take rb rn (sub0 rn 2) (by omega)
  have hd2 : (pv env.x hb hn hn).drop 2 = pv env.x (hb + 2) (sub0 hn 2) (sub0 hn 2) := by
    rw [show (2 : Nat) = (2 : UInt64).toNat from rfl]; exact pv_drop_k hb hn 2 (by omega) (by decide)
  rw [hlo2, hdr, htk, hd2, sumIf_eq, show (4 : UInt64).toNat = 4 from rfl]
  apply sumMap_congr
  intro q hq4
  have hq4 := List.mem_range.1 hq4
  have hqn : (UInt64.ofNat q).toNat = q := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hq4 (by decide))
  have hqq : (UInt64.ofNat q * pow2 (sub0 rn 2)).toNat = q * 2 ^ (rn.toNat - 2) := by
    rw [UInt64.toNat_mul, hqn, hq, Nat.mod_eq_of_lt (by
      have : q * 2 ^ (rn.toNat - 2) ≤ 3 * 2 ^ 30 := Nat.mul_le_mul (by omega) hql
      omega)]
  have hqe : (UInt64.ofNat q * pow2 (sub0 rn 2) + pow2 (sub0 rn 2)).toNat =
      q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2) := by
    rw [add_toNat (by rw [hqq, hq]; have : q * 2 ^ (rn.toNat - 2) ≤ 3 * 2 ^ 30 := Nat.mul_le_mul (by omega) hql; omega), hqq, hq]
  have hcond : (!(baseR + count ≤ UInt64.ofNat q * pow2 (sub0 rn 2) ||
      baseR ≥ UInt64.ofNat q * pow2 (sub0 rn 2) + pow2 (sub0 rn 2))) =
      !(decide (baseR.toNat + count.toNat ≤ q * 2 ^ (rn.toNat - 2)) ||
        decide (baseR.toNat ≥ q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2))) := by
    simp only [UInt64.le_iff_toNat_le, ge_iff_le, he, hqq, hqe]
  rw [hcond]
  by_cases hc : baseR.toNat + count.toNat ≤ q * 2 ^ (rn.toNat - 2) ∨
      baseR.toNat ≥ q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2)
  · have : (!(decide (baseR.toNat + count.toNat ≤ q * 2 ^ (rn.toNat - 2)) ||
        decide (baseR.toNat ≥ q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2)))) = false := by
      rcases hc with c | c <;> simp [c]
    rw [this]; simp only [Bool.false_eq_true, ite_false, hc, ite_true]
  · have : (!(decide (baseR.toNat + count.toNat ≤ q * 2 ^ (rn.toNat - 2)) ||
        decide (baseR.toNat ≥ q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2)))) = true := by
      simp only [not_or] at hc; simp [hc.1, hc.2]
    rw [this]; simp only [ite_true, hc, ite_false]
    have hQ : q * 2 ^ (rn.toNat - 2) ≤ 3 * 2 ^ 30 := Nat.mul_le_mul (by omega) hql
    have ha : (max baseR (UInt64.ofNat q * pow2 (sub0 rn 2))).toNat = max baseR.toNat (q * 2 ^ (rn.toNat - 2)) := by
      rw [max_toNat, hqq]
    have hee : (min (baseR + count) (UInt64.ofNat q * pow2 (sub0 rn 2) + pow2 (sub0 rn 2))).toNat =
        min (baseR.toNat + count.toNat) (q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2)) := by
      rw [min_toNat, he, hqe]
    have a1 : (max baseR (UInt64.ofNat q * pow2 (sub0 rn 2)) - UInt64.ofNat q * pow2 (sub0 rn 2)).toNat =
        max baseR.toNat (q * 2 ^ (rn.toNat - 2)) - q * 2 ^ (rn.toNat - 2) := by
      rw [sub_toNat (by rw [ha, hqq]; omega), ha, hqq]
    have a2 : (baseRho / 4 + (max baseR (UInt64.ofNat q * pow2 (sub0 rn 2)) - baseR)).toNat =
        baseRho.toNat / 4 + (max baseR.toNat (q * 2 ^ (rn.toNat - 2)) - baseR.toNat) := by
      rw [add_toNat (by rw [hd4, sub_toNat (by rw [ha]; omega), ha]; omega), hd4,
        sub_toNat (by rw [ha]; omega), ha]
    have a3 : (min (baseR + count) (UInt64.ofNat q * pow2 (sub0 rn 2) + pow2 (sub0 rn 2)) -
        max baseR (UInt64.ofNat q * pow2 (sub0 rn 2))).toNat =
        min (baseR.toNat + count.toNat) (q * 2 ^ (rn.toNat - 2) + 2 ^ (rn.toNat - 2)) -
          max baseR.toNat (q * 2 ^ (rn.toNat - 2)) := by
      rw [sub_toNat (by rw [hee, ha]; omega), hee, ha]
    rw [mul_def, mul_def, eqIdx_def, eqIdx_def, hqn, hm4,
      shifted_eq' _ _ _ _ _ _ _ _ _ (by rw [hlo]; omega) (by rw [a1]; omega) (by rw [a2]; omega)
        (by rw [a3]; omega), a1, a2, a3]

/-! ### Lane references -/

/-- The lane reference whose tag, sign and magnitude are words `o .. o + 3`
    (`key_weight::lane`). -/
def decLane (w : UInt64 → UInt64) (o : UInt64) : Dsig.Sheetpan.LaneRef :=
  let tag := w o
  let d : Int := if w (o + 1) == 0 then (w (o + 2)).toNat else -((w (o + 2)).toNat : Int)
  if tag == 0 then .same
  else if tag == 1 then .shift d
  else if tag == 2 then .child d
  else if tag == 3 then .stride4 d
  else .fixed (w (o + 2)).toNat

/-- The offset a lane reference adds (zero for `same` and `fixed`). -/
def laneMag : Dsig.Sheetpan.LaneRef → Nat
  | .shift d => d.natAbs
  | .child d => d.natAbs
  | .stride4 d => d.natAbs
  | _ => 0

theorem laneMag_decLane (w : UInt64 → UInt64) (o : UInt64) (h : (w o == 1 || w o == 2 || w o == 3) = true) :
    laneMag (decLane w o) = (w (o + 2)).toNat := by
  unfold decLane
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> simp only [beq_iff_eq] at h <;> simp only [h] <;>
    simp <;> split <;> simp [laneMag]

theorem offset_toNat (l sign mag : UInt64) (h : l.toNat + mag.toNat < 2 ^ 64) :
    (offset l sign mag).toNat =
      ((l.toNat : Int) + (if sign == 0 then (mag.toNat : Int) else -(mag.toNat : Int))).toNat := by
  unfold offset
  by_cases hs : sign == 0
  · simp only [hs, ite_true]; rw [add_toNat h]; omega
  · simp only [hs, ite_false, Bool.false_eq_true]; rw [sub0_toNat]; omega

theorem mul_small (k a : UInt64) (hk : k.toNat ≤ 4) (ha : a.toNat < 2 ^ 30) : (k * a).toNat = k.toNat * a.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  have : k.toNat * a.toNat ≤ 4 * 2 ^ 30 := Nat.mul_le_mul hk (Nat.le_of_lt ha)
  omega

/-- The compiled lane weight is `KeyWeight.laneWeight` of the lane reference
    at word `o`. -/
theorem laneWeightRaw_eq (o rb rn hb hn start count : UInt64) (hrn : rn.toNat < 32)
    (hhn : hn.toNat < 2 ^ 32) (hS : start.toNat < 2 ^ 29) (hC : count.toNat < 2 ^ 31)
    (hM' : laneMag (decLane env.w o) < 2 ^ 29) :
    (laneWeightRaw (H := Model env) o rb rn hb hn start count : E) =
      KeyWeight.laneWeight (decLane env.w o) (pv env.x rb rn rn) (pv env.x hb hn hn)
        start.toNat count.toNat := by
  have hMd : env.w o = 0 ∨ 4 ≤ (env.w o).toNat ∨ (env.w (o + 2)).toNat < 2 ^ 29 := by
    by_cases h0 : env.w o = 0
    · exact Or.inl h0
    by_cases h4 : 4 ≤ (env.w o).toNat
    · exact Or.inr (Or.inl h4)
    right; right
    rw [← laneMag_decLane env.w o (by
      simp only [Bool.or_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.reduceToNat] at h0 ⊢; omega)]
    exact hM'
  unfold laneWeightRaw decLane
  have h2 : ((2 : UInt64) * start).toNat = 2 * start.toNat := mul_small 2 start (by decide) (by omega)
  have h4 : ((4 : UInt64) * start).toNat = 4 * start.toNat := mul_small 4 start (by decide) (by omega)
  have hrd : ∀ i, rd (Model env) i = env.w i := fun _ => rfl
  simp only [hrd]
  split
  · exact shifted_eq' _ _ _ _ _ _ _ _ _ hrn (by omega) (by omega) (by omega)
  rename_i ht0
  have ht0' : env.w o ≠ 0 := fun e => ht0 (by rw [e]; rfl)
  by_cases hge4 : 4 ≤ (env.w o).toNat
  · have n1 : (env.w o == 1) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj]; have : (1 : UInt64).toNat = 1 := rfl; omega
    have n2 : (env.w o == 2) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj]; have : (2 : UInt64).toNat = 2 := rfl; omega
    have n3 : (env.w o == 3) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj]; have : (3 : UInt64).toNat = 3 := rfl; omega
    simp only [n1, n2, n3, Bool.false_eq_true, ite_false]
    rw [mul_def, rangeSum_eq _ _ _ _ (by omega) (by omega), eqIdx_def]; rfl
  have hM : (env.w (o + 2)).toNat < 2 ^ 29 := by
    rcases hMd with h | h | h
    · exact absurd h ht0'
    · exact absurd h hge4
    · exact h
  have o1 := offset_toNat start (env.w (o + 1)) (env.w (o + 2)) (by omega)
  have o2 := offset_toNat (2 * start) (env.w (o + 1)) (env.w (o + 2)) (by rw [h2]; omega)
  have o4 := offset_toNat (4 * start) (env.w (o + 1)) (env.w (o + 2)) (by rw [h4]; omega)
  rw [h2] at o2; rw [h4] at o4
  split
  · rw [shifted_eq' _ _ _ _ _ _ _ _ _ hrn (by omega) (by rw [o1]; omega) (by omega), o1]; rfl
  split
  · rw [child_eq _ _ _ _ _ _ _ hrn hhn (by omega) (by omega) (by rw [o2]; omega), o2]; rfl
  split
  · rw [stride4_eq _ _ _ _ _ _ _ hrn hhn (by omega) (by omega) (by rw [o4]; omega), o4]; rfl
  · rw [mul_def, rangeSum_eq _ _ _ _ (by omega) (by omega), eqIdx_def]; rfl

/-- The compiled lane weight is `KeyWeight.laneWeight` of the lane reference
    at word `o`. At the model nothing is kept (`found` is false), so the kept
    value is the computed one; that `key_weight.rs`'s table returns, under a
    key, the value kept under it in the same evaluation is outside the proof,
    as the field operations are. -/
theorem laneWeight_eq (o rb rn hb hn start count : UInt64) (hrn : rn.toNat < 32)
    (hhn : hn.toNat < 2 ^ 32) (hS : start.toNat < 2 ^ 29) (hC : count.toNat < 2 ^ 31)
    (hM' : laneMag (decLane env.w o) < 2 ^ 29) :
    (laneWeight (H := Model env) o rb rn hb hn start count : E) =
      KeyWeight.laneWeight (decLane env.w o) (pv env.x rb rn rn) (pv env.x hb hn hn)
        start.toNat count.toNat :=
  laneWeightRaw_eq o rb rn hb hn start count hrn hhn hS hC hM'

end model

#assert_std_axioms shifted_eq
#assert_std_axioms rangeSum_eq
#assert_std_axioms child_eq
#assert_std_axioms stride4_eq
#assert_std_axioms laneWeight_eq

end PanZk.Zkvm.KeyWeightCSound
