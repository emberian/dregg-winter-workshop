import Dsig.Verifier.IntMulC
import Dsig.Piop.TwistClosedForms
import Dsig.BinField.Algebra
import Dsig.Tactics.StdAxioms

/-! # The compiled multiplier receiver's kernels against their sums

`Dsig.Verifier.IntMulC` is the scalar code of the public computations of
`IntMulCo::verify_in`; its operations act on handles and on tokens of a scratch list. Here
they act on a commutative ring `F` (`Dsig.Piop.LawfulCommRing`) itself and on a state `St`
(`Model`, `Tok`): the ring operations, the zero test as equality with zero, `frob h j` as `j`
squarings (`Dsig.BinField.sqIter`), `gpow o` as the generator's power at the weight of the
statement's words `o .. o + 4` (`weight`), `basis t j` as `j` squarings of the environment's
`basis(t)`, `eqIdx` as `Dsig.Piop.Twist.eqTab` of the scratch entries it names, the scratch list
with `push` appending and `get` reading an entry (zero past the end), `recv` appending the
prover's message for the challenges drawn so far, `draw` appending the next challenge, and
`assertZero` conjoining `h = 0` to the state's verdict. That the Rust operations compute these
(products and sums of `GF(2^320)`, the `eq` tables, `frobenius`, `pow_weight`,
`basis_frobenius`, the transcript's absorb and draw in this order, a list that refuses a stale
token) is the kernels' contract outside the proof, discharged by `dsig-slab/src/intmul_lean.rs`
and its tests, as in `Dsig.Verifier.UnifiedCSound` and `Dsig.Verifier.WiringCSound`.

Every kernel equals its sum for every input; the hypotheses say that the positions it computes
in `UInt64` do not wrap and, for a kernel that pushes several entries, that the entries it reads
lie below the scratch list's length at entry (so its own pushes do not move them). The Dyn
receiver's layout discharges both: every vector it names was pushed before the kernel runs, and
its scratch list stays far below `2 ^ 64` entries.

* `eqPts_eq`: `eqPts` is `eqPoints` of the two vectors.
* `colFold_eq`, `frobSum_eq`, `maskGather_eq`, `gatherListed_eq`: one push of the sum; `top_eq`
  reads a pushed value back.
* `twistTab_eq`: block `j` is `r1` squared `j` times coordinatewise, then `eqPoints` of it with
  `r2`; `twistAt_twistTab` reads that `eqPoints` back from any later list.
* `wCols_twistTab`: `W_(c0+i)(r2) = eq(γ, c0 + i) eq_points(r1^(2^(lb-1-i)), r2)`.
* `powTab_eq`: entry `s` is `sqIter h0 s`.
* `runFold_eq`, `runFold_mle`: word `u`'s weight is `Σ_{j<64} eq(θ, j) (η coef(j + 64 u))`, the
  multilinear extension of the word's table at `θ` (`Runs.wTab`'s form).
* `runA_eq`, `runB_eq`, `runC_eq`: `runFold` with `Shape.coefA`'s (`coefA`), the sent columns'
  and `Shape.coefC`'s (`coefC`) coefficients; `runA` and `runC` push their powers
  `g^(u 2^(s + lb - 1))` and `g^(v 2^s)` first.
* `basisTab_eq`, `basisTab_getD`: the basis folds `basisFold`.
* `maskCols_eq`, `maskCols_basisTab`: the mask word weights; after `basisTab`, the sum of the
  word weights of `Plan.maskRuns`' runs `2c` and `2c + 1`.
* `gatherStrided_eq`, `gatherStrided_rows`: the strided gather's closed form, and that it equals
  the sum over its rows (`strided_rows`, through `eqTab_split` and `Twist.mle_eqTab`).
-/

namespace Dsig.Verifier.IntMulCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (npow sqIter sqIter_eq npow_add)

set_option autoImplicit false

/-! ## Loops -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    IntMulC.loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using IntMulC.loop.induct n f with
  | case1 i acc h ih =>
    rw [IntMulC.loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [IntMulC.loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

/-- A loop from zero is the fold over its indices. -/
theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    IntMulC.loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-! ## `UInt64` arithmetic without wrap -/

theorem u_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem u_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.2 h)

theorem u_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem u_addk {b : UInt64} {k : Nat} (h : b.toNat + k < 2 ^ 64) : (b + UInt64.ofNat k).toNat = b.toNat + k := by
  rw [u_add (by rw [u_ofNat (by omega)]; exact h), u_ofNat (by omega)]

theorem u_lt (a : UInt64) (k : Nat) (hk : k < 2 ^ 64) : (UInt64.ofNat k < a) = (k < a.toNat) := by
  rw [eq_iff_iff, UInt64.lt_iff_toNat_lt, u_ofNat hk]

theorem u_beq0 (k : Nat) (hk : k < 2 ^ 64) : (UInt64.ofNat k == 0) = decide (k = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, u_ofNat hk]
  rfl

/-! ## The model -/

variable {F : Type} [LawfulCommRing F]

/-- The environment of an evaluation: the generator, `basis(t)`, the statement's words, the
prover's strategy (`Dsig.Spine.IntMulSound.Strat F`: the message of tag `k` after the challenges
drawn so far) and the challenges in the order drawn. -/
structure Env (F : Type) where
  g : F
  basis : Nat → F
  w : UInt64 → UInt64
  P : List F → Nat → List F
  ch : List F

/-- The state of an evaluation: the scratch list, the number of challenges drawn, and whether
every `assertZero` so far held. -/
structure St (F : Type) where
  s : List F
  d : Nat
  ok : Bool

/-- The weight whose five little-endian 64-bit limbs are the statement's words `o .. o + 4`
(`intmul::pow_weight`). -/
def weight (env : Env F) (o : UInt64) : Nat :=
  ((List.range 5).map fun i => (env.w (o + UInt64.ofNat i)).toNat * 2 ^ (64 * i)).sum

/-- The `n` entries of `s` from `b`, zero past the end. -/
def vec (s : List F) (b n : Nat) : List F := (List.range n).map fun k => s.getD (b + k) zero

/-- Field elements of the model: `F`, with the operations of `env`. -/
abbrev Model (_ : Env F) : Type := F

/-- Tokens of the model: states. -/
abbrev Tok (_ : Env F) : Type := St F

noncomputable instance model (env : Env F) : IntMulC.Ops (Model env) (Tok env) where
  mul a b := (mul a b : F)
  add a b := (add a b : F)
  sub a b := (sub a b : F)
  zero := (zero : F)
  one := (one : F)
  isZero h := @decide ((h : F) = zero) (Classical.propDecidable _)
  frob h j := sqIter (h : F) j.toNat
  gpow o := npow env.g (weight env o)
  basis t j := sqIter (env.basis t.toNat) j.toNat
  eqIdx t b n i := eqTab (vec t.s b.toNat n.toNat) i.toNat
  word := env.w
  push t h := { t with s := t.s ++ [h] }
  get t i := t.s.getD i.toNat zero
  len t := UInt64.ofNat t.s.length
  recv t tag k :=
    { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero }
  draw t := { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 }
  assertZero t h := { t with ok := t.ok && @decide ((h : F) = zero) (Classical.propDecidable _) }

section model

variable {env : Env F}

@[simp] theorem mul_def (a b : Model env) : (IntMulC.Ops.mul a b : Model env) = (mul (a : F) b : F) := rfl
@[simp] theorem add_def (a b : Model env) : (IntMulC.Ops.add a b : Model env) = (add (a : F) b : F) := rfl
@[simp] theorem sub_def (a b : Model env) : (IntMulC.Ops.sub a b : Model env) = (sub (a : F) b : F) := rfl
@[simp] theorem zero_def : (IntMulC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (IntMulC.one : Model env) = (one : F) := rfl
@[simp] theorem frob_def (h : Model env) (j : UInt64) :
    (IntMulC.Ops.frob h j : Model env) = sqIter (h : F) j.toNat := rfl
@[simp] theorem gpow_def (o : UInt64) : (IntMulC.Ops.gpow o : Model env) = npow env.g (weight env o) := rfl
@[simp] theorem basis_def (t j : UInt64) :
    (IntMulC.Ops.basis t j : Model env) = sqIter (env.basis t.toNat) j.toNat := rfl
@[simp] theorem eqIdx_def (t : Tok env) (b n i : UInt64) :
    (IntMulC.Ops.eqIdx t b n i : Model env) = eqTab (vec t.s b.toNat n.toNat) i.toNat := rfl
@[simp] theorem word_def (i : UInt64) : IntMulC.Ops.word (Model env) i = env.w i := rfl
@[simp] theorem push_def (t : Tok env) (h : Model env) :
    IntMulC.Ops.push t h = ({ t with s := t.s ++ [(h : F)] } : St F) := rfl
@[simp] theorem get_def (t : Tok env) (i : UInt64) :
    (IntMulC.Ops.get t i : Model env) = t.s.getD i.toNat zero := rfl
@[simp] theorem len_def (t : Tok env) : IntMulC.Ops.len (H := Model env) t = UInt64.ofNat t.s.length := rfl

end model

/-! ## Lists -/

theorem getD_left (l l' : List F) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n zero = l.getD n zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_mid (l l' : List F) (n : Nat) :
    (l ++ l').getD (l.length + n) zero = l'.getD n zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_range_map (v : Nat → F) (L k : Nat) (h : k < L) :
    ((List.range L).map v).getD k zero = v k := by
  simp [h]

theorem vec_length (s : List F) (b n : Nat) : (vec s b n).length = n := by simp [vec]

theorem vec_left (s pre : List F) (b n : Nat) (h : b + n ≤ s.length) : vec (s ++ pre) b n = vec s b n := by
  unfold vec
  exact List.map_congr_left fun k hk => getD_left _ _ _ (by have := List.mem_range.1 hk; omega)

theorem vec_mid (s q : List F) (k n : Nat) : vec (s ++ q) (s.length + k) n = vec q k n := by
  unfold vec
  exact List.map_congr_left fun j _ => by rw [Nat.add_assoc, getD_mid]

theorem vec_range_map (v : Nat → F) (n : Nat) : vec ((List.range n).map v) 0 n = (List.range n).map v := by
  unfold vec
  exact List.map_congr_left fun k hk => by rw [Nat.zero_add, getD_range_map _ _ _ (List.mem_range.1 hk)]

theorem vec_succ (s : List F) (c n : Nat) : vec s c (n + 1) = s.getD c zero :: vec s (c + 1) n := by
  simp only [vec, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, Function.comp_def]
  congr 1
  exact List.map_congr_left fun k _ => by rw [Nat.add_assoc, Nat.add_comm 1 k]

theorem vec_add (s : List F) (b n₁ n₂ : Nat) : vec s b (n₁ + n₂) = vec s b n₁ ++ vec s (b + n₁) n₂ := by
  simp only [vec, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

theorem vec_getD (s : List F) (b n k : Nat) (h : k < n) : (vec s b n).getD k zero = s.getD (b + k) zero := by
  simp [vec, h]

/-! ## Sums, pushes and the last entry -/

section kernels

variable {env : Env F}

theorem sum_eq (n : UInt64) (f : UInt64 → Model env) :
    (IntMulC.sum n f : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) n.toNat := by
  unfold IntMulC.sum
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (IntMulC.Ops.add a (f (UInt64.ofNat k)) : Model env))
      (IntMulC.zero : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

/-- A loop of pushes whose `k`-th value, read after the first `k` pushes, is `v k` pushes the
`v k`. -/
theorem pushAll_eq (t : Tok env) (n : UInt64) (f : Tok env → UInt64 → Model env) (v : Nat → F)
    (hf : ∀ k, k < n.toNat → (f { t with s := t.s ++ (List.range k).map v } (UInt64.ofNat k) : F) = v k) :
    IntMulC.pushAll t n f = ({ t with s := t.s ++ (List.range n.toNat).map v } : St F) := by
  unfold IntMulC.pushAll
  rw [loop_eq]
  suffices h : ∀ m, m ≤ n.toNat → (List.range m).foldl (fun a k => IntMulC.Ops.push a (f a (UInt64.ofNat k))) t =
      ({ t with s := t.s ++ (List.range m).map v } : St F) from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, push_def]
    rw [hf m (by omega)]
    simp [List.append_assoc]

/-- The last entry of a list that ends in `c` is `c`. -/
theorem top_eq (t : Tok env) (c : F) (h : t.s.length + 1 < 2 ^ 64) :
    (IntMulC.top (H := Model env) ({ t with s := t.s ++ [c] } : St F) : F) = c := by
  simp only [IntMulC.top, get_def, len_def, List.length_append, List.length_singleton]
  have h1 : (UInt64.ofNat (t.s.length + 1) - 1).toNat = t.s.length := by
    rw [u_sub (by rw [u_ofNat h]; simp), u_ofNat h]; simp
  rw [h1]
  simp [List.getD_eq_getElem?_getD]

/-! ## `eqPts` -/

theorem eqTerm_eq (t : Tok env) (xb yb k : UInt64) (hx : xb.toNat + k.toNat < 2 ^ 64)
    (hy : yb.toNat + k.toNat < 2 ^ 64) :
    (IntMulC.eqTerm (H := Model env) t xb yb k : F) =
      eqBit (t.s.getD (xb.toNat + k.toNat) zero) (t.s.getD (yb.toNat + k.toNat) zero) := by
  show eqBit (t.s.getD (xb + k).toNat zero) (t.s.getD (yb + k).toNat zero) = _
  rw [u_add hx, u_add hy]

/-- `eqFrom` from `k` is the right fold of the first `k` factors onto `acc`. -/
theorem eqFrom_eq (t : Tok env) (xb yb : UInt64) : ∀ (n : Nat) (acc : F), xb.toNat + n < 2 ^ 64 →
    yb.toNat + n < 2 ^ 64 →
    (IntMulC.eqFrom (H := Model env) t xb yb (UInt64.ofNat n) acc : F) =
      (List.range n).foldr (fun m a => mul (eqBit (t.s.getD (xb.toNat + m) zero) (t.s.getD (yb.toNat + m) zero)) a) acc := by
  intro n
  induction n with
  | zero => intro acc _ _; rw [IntMulC.eqFrom]; simp
  | succ n ih =>
    intro acc hx hy
    have hn : n + 1 < 2 ^ 64 := by have := xb.toNat_lt; omega
    rw [IntMulC.eqFrom, dite_eq_left_of_eq_true (eq_true <| UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat hn]; simp))]
    have e : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
      apply UInt64.toNat_inj.1
      rw [u_sub (by rw [u_ofNat hn]; simp), u_ofNat hn, u_ofNat (by omega)]; rfl
    rw [e, ih _ (by omega) (by omega), List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, mul_def]
    rw [eqTerm_eq t xb yb _ (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega)]; omega),
      u_ofNat (by omega)]

theorem foldr_eqPoints (s : List F) : ∀ (n b b' : Nat),
    (List.range n).foldr (fun m a => mul (eqBit (s.getD (b + m) zero) (s.getD (b' + m) zero)) a) one =
      eqPoints (vec s b n) (vec s b' n) := by
  intro n
  induction n with
  | zero => intro b b'; simp [vec, eqPoints]
  | succ n ih =>
    intro b b'
    rw [vec_succ, vec_succ, eqPoints, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
      ← ih (b + 1) (b' + 1)]
    have e : (fun m a => mul (eqBit (s.getD (b + (m + 1)) zero) (s.getD (b' + (m + 1)) zero)) a) =
        (fun m a => mul (eqBit (s.getD (b + 1 + m) zero) (s.getD (b' + 1 + m) zero)) a) := by
      funext m a
      rw [show b + (m + 1) = b + 1 + m by omega, show b' + (m + 1) = b' + 1 + m by omega]
    simp only [Nat.add_zero]
    rw [e]

/-- **`eqPts` is `eq_points`.** For every state and two vectors of `n` scratch entries whose
positions fit in `UInt64`, `eqPts` is `Dsig.Piop.Twist.eqPoints` of them, the first factor
outermost. The positions are the Dyn receiver's layout. -/
theorem eqPts_eq (t : Tok env) (xb yb n : UInt64) (hx : xb.toNat + n.toNat < 2 ^ 64)
    (hy : yb.toNat + n.toNat < 2 ^ 64) :
    (IntMulC.eqPts (H := Model env) t xb yb n : F) =
      eqPoints (vec t.s xb.toNat n.toNat) (vec t.s yb.toNat n.toNat) := by
  unfold IntMulC.eqPts
  have e : (IntMulC.eqFrom (H := Model env) t xb yb n IntMulC.one : F) =
      IntMulC.eqFrom (H := Model env) t xb yb (UInt64.ofNat n.toNat) one := by
    rw [UInt64.ofNat_toNat]; rfl
  rw [e, eqFrom_eq t xb yb n.toNat one hx hy, foldr_eqPoints]

/-! ## Columns and the Frobenius step -/

/-- **`colFold` pushes `Σ_{i < len} eq(ρ, i) (ŝ_(cb+i) + 1)`**, `ρ` the `kv` entries from `rb`.
The bound on `cb + len` is the Dyn receiver's layout. -/
theorem colFold_eq (t : Tok env) (rb kv cb len : UInt64) (hc : cb.toNat + len.toNat < 2 ^ 64) :
    IntMulC.colFold (H := Model env) t rb kv cb len =
      ({ t with s := (t.s ++ [sumTo (fun i => mul (eqTab (vec t.s rb.toNat kv.toNat) i)
        (add (t.s.getD (cb.toNat + i) zero) one)) len.toNat]) } : St F) := by
  unfold IntMulC.colFold
  rw [push_def, sum_eq]
  congr 3
  apply sumTo_congr
  intro i hi
  simp only [mul_def, add_def, eqIdx_def, get_def, one_def, u_ofNat (show i < 2 ^ 64 by omega),
    u_addk (show cb.toNat + i < 2 ^ 64 by omega)]

/-- **`frobSum` pushes `Σ_{i < lb} eq(γ, c0 + i) ŝ_(cb+c0+i)^(2^(lb-1-i))`**, `γ` the `kb`
entries from `gb`. The bounds are the Dyn receiver's layout. -/
theorem frobSum_eq (t : Tok env) (gb kb c0 cb lb : UInt64) (hc : c0.toNat + lb.toNat < 2 ^ 64)
    (hcb : cb.toNat + c0.toNat + lb.toNat < 2 ^ 64) :
    IntMulC.frobSum (H := Model env) t gb kb c0 cb lb =
      ({ t with s := (t.s ++ [sumTo (fun i => mul (eqTab (vec t.s gb.toNat kb.toNat) (c0.toNat + i))
        (sqIter (t.s.getD (cb.toNat + c0.toNat + i) zero) (lb.toNat - 1 - i))) lb.toNat]) } : St F) := by
  unfold IntMulC.frobSum
  rw [push_def, sum_eq]
  congr 3
  apply sumTo_congr
  intro i hi
  have h1 : (cb + c0).toNat = cb.toNat + c0.toNat := u_add (by omega)
  have h2 : (lb - 1 - UInt64.ofNat i).toNat = lb.toNat - 1 - i := by
    rw [u_sub (by rw [u_sub (by simp; omega), u_ofNat (by omega)]; simp; omega),
      u_sub (by simp; omega), u_ofNat (by omega)]
    simp
  simp only [mul_def, eqIdx_def, get_def, frob_def, u_addk (show c0.toNat + i < 2 ^ 64 by omega), h2]
  rw [u_addk (by rw [h1]; omega), h1]

/-! ## Powers -/

theorem sqIter_succ' (a : F) : ∀ k, sqIter a (k + 1) = mul (sqIter a k) (sqIter a k)
  | 0 => rfl
  | k + 1 => by
    show sqIter (mul a a) (k + 1) = mul (sqIter (mul a a) k) (sqIter (mul a a) k)
    exact sqIter_succ' (mul a a) k

theorem sqIter_add (a : F) : ∀ m n, sqIter (sqIter a m) n = sqIter a (m + n)
  | m, 0 => rfl
  | m, n + 1 => by
    rw [← Nat.add_assoc, sqIter_succ', sqIter_succ', sqIter_add a m n]

theorem npow_npow' (f : F) (a : Nat) : ∀ b, npow (npow f a) b = npow f (a * b)
  | 0 => by rw [Nat.mul_zero]; rfl
  | b + 1 => by
    show mul (npow f a) (npow (npow f a) b) = npow f (a * (b + 1))
    rw [npow_npow' f a b, ← npow_add, Nat.mul_succ, Nat.add_comm]

/-- `(g^u)^(2^k) = g^(u 2^k)`. -/
theorem sqIter_npow (g : F) (u k : Nat) : sqIter (npow g u) k = npow g (u * 2 ^ k) := by
  rw [sqIter_eq, npow_npow']

/-- **`powTab` pushes `h0^(2^s)` for `s < cnt`**, each entry `sqIter h0 s`. The bound on the
list is the Dyn receiver's (its scratch list stays below `2 ^ 64` entries). -/
theorem powTab_eq (t : Tok env) (h0 : F) (cnt : UInt64) (hl : t.s.length + cnt.toNat < 2 ^ 64) :
    IntMulC.powTab (H := Model env) t h0 cnt =
      ({ t with s := t.s ++ (List.range cnt.toNat).map fun s => sqIter h0 s } : St F) := by
  unfold IntMulC.powTab
  apply pushAll_eq
  intro k hk
  simp only [len_def]
  rw [u_beq0 k (by omega)]
  rcases k with _ | k
  · rfl
  · simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, get_def, mul_def]
    have e1 : (UInt64.ofNat t.s.length + UInt64.ofNat (k + 1)).toNat = t.s.length + (k + 1) := by
      rw [u_add (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega), u_ofNat (by omega), u_ofNat (by omega)]
    have e : (UInt64.ofNat t.s.length + UInt64.ofNat (k + 1) - 1).toNat = t.s.length + k := by
      rw [u_sub (by rw [e1]; simp only [UInt64.reduceToNat]; omega), e1]; simp
    rw [e, getD_mid, getD_range_map _ _ _ (by omega), ← sqIter_succ']

/-! ## Loops of blocks -/

omit [LawfulCommRing F] in
theorem flatMap_length (B : Nat → List F) (w : Nat) (hB : ∀ j, (B j).length = w) : ∀ m,
    ((List.range m).flatMap B).length = m * w
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_length B w hB m,
      List.flatMap_singleton, hB, Nat.succ_mul]

theorem flatMap_getD (B : Nat → List F) (w : Nat) (hB : ∀ j, (B j).length = w) : ∀ m j k, j < m → k < w →
    ((List.range m).flatMap B).getD (j * w + k) zero = (B j).getD k zero
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, j, k, hj, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hjm : j < m
    · have h1 := Nat.mul_le_mul_right w (show j + 1 ≤ m by omega)
      rw [Nat.succ_mul] at h1
      rw [getD_left _ _ _ (by rw [flatMap_length B w hB]; omega), flatMap_getD B w hB m j k hjm hk]
    · have hj' : j = m := by omega
      subst hj'
      rw [← flatMap_length B w hB j, getD_mid]

omit [LawfulCommRing F] in
/-- A loop whose step `k` appends the block `B k` appends the blocks. -/
theorem loop_blocks (n : UInt64) (f : Tok env → UInt64 → Tok env) (t : Tok env) (B : Nat → List F)
    (hf : ∀ k, k < n.toNat → f ({ t with s := t.s ++ (List.range k).flatMap B } : St F) (UInt64.ofNat k) =
      ({ t with s := t.s ++ (List.range (k + 1)).flatMap B } : St F)) :
    IntMulC.loop n f 0 t = ({ t with s := t.s ++ (List.range n.toNat).flatMap B } : St F) := by
  rw [loop_eq]
  suffices h : ∀ m, m ≤ n.toNat → (List.range m).foldl (fun a k => f a (UInt64.ofNat k)) t =
      ({ t with s := t.s ++ (List.range m).flatMap B } : St F) from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hf m (by omega), List.range_succ]

/-! ## The twist table -/

/-- Block `j` of a twist table: `r1` squared `j` times coordinatewise, then `eq_points` of it
with `r2`. -/
def twBlock (r1 r2 : List F) (j : Nat) : List F :=
  r1.map (fun x => sqIter x j) ++ [eqPoints (r1.map fun x => sqIter x j) r2]

theorem twBlock_length (r1 r2 : List F) (j : Nat) : (twBlock r1 r2 j).length = r1.length + 1 := by
  simp [twBlock]

theorem u_succ {n : UInt64} (h : n.toNat + 1 < 2 ^ 64) : (n + 1).toNat = n.toNat + 1 := u_add (by simpa using h)

/-- **`twistTab` appends the twist table.** For every state whose scratch list holds `r1` and
`r2` (`n` entries from `r1b` and `r2b`) and leaves room for `J (n + 1)` entries, block `j < J`
of what it appends is `r1` squared `j` times coordinatewise, then `eq_points` of that with `r2`.
The hypotheses are the Dyn receiver's layout. -/
theorem twistTab_eq (t : Tok env) (r1b r2b n J : UInt64) (h1 : r1b.toNat + n.toNat ≤ t.s.length)
    (h2 : r2b.toNat + n.toNat ≤ t.s.length) (hl : t.s.length + J.toNat * (n.toNat + 1) < 2 ^ 64) :
    IntMulC.twistTab (H := Model env) t r1b r2b n J =
      ({ t with s := (t.s ++ ((List.range J.toNat).flatMap
        (twBlock (vec t.s r1b.toNat n.toNat) (vec t.s r2b.toNat n.toNat)))) } : St F) := by
  unfold IntMulC.twistTab
  apply loop_blocks
  intro k hk
  have hJ := J.toNat_lt
  have hkN := Nat.mul_le_mul_right (n.toNat + 1) (show k + 1 ≤ J.toNat by omega)
  rw [Nat.succ_mul] at hkN
  generalize hX : k * (n.toNat + 1) = X at hkN
  have hn1 : (n + 1).toNat = n.toNat + 1 := u_succ (by omega)
  have hkX : (UInt64.ofNat k * (n + 1)).toNat = X := by
    rw [u_mul (by rw [hn1, u_ofNat (by omega)]; omega), hn1, u_ofNat (by omega), hX]
  have hcur : (UInt64.ofNat t.s.length + UInt64.ofNat k * (n + 1)).toNat = t.s.length + X := by
    rw [u_add (by rw [hkX, u_ofNat (by omega)]; omega), hkX, u_ofNat (by omega)]
  generalize hr1 : vec t.s r1b.toNat n.toNat = r1
  generalize hr2 : vec t.s r2b.toNat n.toNat = r2
  have hfl : ((List.range k).flatMap (twBlock r1 r2)).length = X := by
    rw [flatMap_length _ (n.toNat + 1) (fun j => by rw [twBlock_length, ← hr1, vec_length]), hX]
  generalize hFL : (List.range k).flatMap (twBlock r1 r2) = FL at hfl
  dsimp only
  simp only [len_def]
  rw [pushAll_eq _ n _ (fun i => sqIter (t.s.getD (r1b.toNat + i) zero) k)]
  · generalize hM : (List.range n.toNat).map (fun i => sqIter (t.s.getD (r1b.toNat + i) zero) k) = M
    have hv : vec (t.s ++ (FL ++ M)) (t.s.length + X) n.toNat = M := by
      rw [← List.append_assoc, ← hfl, ← List.length_append, ← Nat.add_zero (t.s ++ FL).length, vec_mid, ← hM,
        vec_range_map]
    have hv2 : vec (t.s ++ (FL ++ M)) r2b.toNat n.toNat = r2 := by rw [vec_left _ _ _ _ (by omega), hr2]
    have hM' : M = r1.map (fun x => sqIter x k) := by
      simp only [← hM, ← hr1, vec, List.map_map, Function.comp_def]
    simp only [IntMulC.twistBlock, push_def]
    rw [eqPts_eq _ _ _ _ (by rw [hcur]; simp; omega) (by omega)]
    simp only [hcur, List.append_assoc]
    rw [hv, hv2, List.range_succ, List.flatMap_append, List.flatMap_singleton, hFL, hM']
    simp only [twBlock]
  · intro i hi
    have hi' : (UInt64.ofNat i).toNat = i := u_ofNat (by omega)
    rw [u_beq0 k (by omega)]
    rcases k with _ | k
    · simp only [decide_true, ite_true, get_def]
      rw [u_add (by rw [hi']; omega), hi', List.append_assoc, getD_left _ _ _ (by omega)]
      rfl
    · simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, get_def, mul_def]
      have hY : X = k * (n.toNat + 1) + (n.toNat + 1) := by rw [← hX, Nat.succ_mul]
      have hpos : (UInt64.ofNat t.s.length + UInt64.ofNat (k + 1) * (n + 1) - (n + 1) + UInt64.ofNat i).toNat =
          t.s.length + (k * (n.toNat + 1) + i) := by
        rw [u_add (by rw [u_sub (by rw [hcur, hn1]; omega), hcur, hn1, hi']; omega),
          u_sub (by rw [hcur, hn1]; omega), hcur, hn1, hi']
        omega
      rw [hpos, getD_left _ _ _ (by rw [List.length_append, hfl]; omega),
        getD_mid, ← hFL, flatMap_getD _ (n.toNat + 1) (fun j => by rw [twBlock_length, ← hr1, vec_length]) _ _ _
          (by omega) (by omega), twBlock, getD_left _ _ _ (by rw [List.length_map, ← hr1, vec_length]; omega),
        show (r1.map fun x => sqIter x k).getD i zero = sqIter (t.s.getD (r1b.toNat + i) zero) k by
          rw [← hr1]; simp [vec, hi], ← sqIter_succ']

theorem getD_concat (A : List F) (e : F) (k : Nat) (h : A.length = k) : (A ++ [e]).getD k zero = e := by
  subst h; simp [List.getD_eq_getElem?_getD]

/-- Entry `n` of block `j < J` of `twistTab`'s output is `eq_points(r1^(2^j), r2)`. -/
theorem twistTab_getD (t : Tok env) (r1b r2b n J : UInt64) (h1 : r1b.toNat + n.toNat ≤ t.s.length)
    (h2 : r2b.toNat + n.toNat ≤ t.s.length) (hl : t.s.length + J.toNat * (n.toNat + 1) < 2 ^ 64)
    (j : Nat) (hj : j < J.toNat) :
    (IntMulC.twistTab (H := Model env) t r1b r2b n J).s.getD (t.s.length + j * (n.toNat + 1) + n.toNat) zero =
      eqPoints ((vec t.s r1b.toNat n.toNat).map fun x => sqIter x j) (vec t.s r2b.toNat n.toNat) := by
  rw [twistTab_eq t r1b r2b n J h1 h2 hl, Nat.add_assoc, getD_mid,
    flatMap_getD _ (n.toNat + 1) (fun j => by rw [twBlock_length, vec_length]) _ _ _ hj (by omega), twBlock,
    getD_concat _ _ _ (by rw [List.length_map, vec_length])]

theorem twistTab_length (t : Tok env) (r1b r2b n J : UInt64) (h1 : r1b.toNat + n.toNat ≤ t.s.length)
    (h2 : r2b.toNat + n.toNat ≤ t.s.length) (hl : t.s.length + J.toNat * (n.toNat + 1) < 2 ^ 64) :
    (IntMulC.twistTab (H := Model env) t r1b r2b n J).s.length = t.s.length + J.toNat * (n.toNat + 1) := by
  rw [twistTab_eq t r1b r2b n J h1 h2 hl, List.length_append,
    flatMap_length _ (n.toNat + 1) (fun j => by rw [twBlock_length, vec_length])]

/-- **`twistAt` reads the twist table back.** On any list that extends `twistTab`'s output at
`t`, `twistAt` at the table's first position and `j < J` is `eq_points(r1^(2^j), r2)`. The
hypotheses are `twistTab_eq`'s and the Dyn receiver's order of kernels. -/
theorem twistAt_twistTab (t t' : Tok env) (r1b r2b n J j : UInt64) (h1 : r1b.toNat + n.toNat ≤ t.s.length)
    (h2 : r2b.toNat + n.toNat ≤ t.s.length) (hl : t.s.length + J.toNat * (n.toNat + 1) < 2 ^ 64)
    (hp : (IntMulC.twistTab (H := Model env) t r1b r2b n J).s <+: t'.s) (hj : j.toNat < J.toNat) :
    (IntMulC.twistAt (H := Model env) t' (UInt64.ofNat t.s.length) n j : F) =
      eqPoints ((vec t.s r1b.toNat n.toNat).map fun x => sqIter x j.toNat) (vec t.s r2b.toNat n.toNat) := by
  obtain ⟨rest, hrest⟩ := hp
  have hkN := Nat.mul_le_mul_right (n.toNat + 1) (show j.toNat + 1 ≤ J.toNat by omega)
  rw [Nat.succ_mul] at hkN
  have hlen := twistTab_length t r1b r2b n J h1 h2 hl
  generalize hX : j.toNat * (n.toNat + 1) = X at hkN
  have hn1 : (n + 1).toNat = n.toNat + 1 := u_succ (by omega)
  have hjX : (j * (n + 1)).toNat = X := by rw [u_mul (by rw [hn1]; omega), hn1, hX]
  have hpos : (UInt64.ofNat t.s.length + j * (n + 1) + n).toNat = t.s.length + X + n.toNat := by
    rw [u_add (by rw [u_add (by rw [hjX, u_ofNat (by omega)]; omega), hjX, u_ofNat (by omega)]; omega),
      u_add (by rw [hjX, u_ofNat (by omega)]; omega), hjX, u_ofNat (by omega)]
  simp only [IntMulC.twistAt, get_def]
  rw [hpos, ← hrest, getD_left _ _ _ (by rw [hlen]; omega), ← hX, twistTab_getD t r1b r2b n J h1 h2 hl _ hj]

theorem lb_sub (lb : UInt64) (i : Nat) (hi : i < lb.toNat) : (lb - 1 - UInt64.ofNat i).toNat = lb.toNat - 1 - i := by
  have := lb.toNat_lt
  rw [u_sub (by rw [u_sub (by simp; omega), u_ofNat (by omega)]; simp; omega), u_sub (by simp; omega),
    u_ofNat (by omega)]
  simp

/-- **`wCols` pushes `W_(c0+i)(r2) = eq(γ, c0 + i) eq_points(r1^(2^(lb-1-i)), r2)`** for `i < lb`,
reading a twist table `twistTab` built at `t0` (any list that extends it), `γ` the `kb` entries
from `gb`. The hypotheses are `twistTab_eq`'s, the order of kernels and the Dyn receiver's
layout (`lb ≤ J`: the table has a block per Frobenius power). -/
theorem wCols_twistTab (t0 t : Tok env) (r1b r2b n J gb kb c0 lb : UInt64)
    (h1 : r1b.toNat + n.toNat ≤ t0.s.length) (h2 : r2b.toNat + n.toNat ≤ t0.s.length)
    (hl : t0.s.length + J.toNat * (n.toNat + 1) < 2 ^ 64)
    (hp : (IntMulC.twistTab (H := Model env) t0 r1b r2b n J).s <+: t.s) (hlb : lb.toNat ≤ J.toNat)
    (hg : gb.toNat + kb.toNat ≤ t.s.length) (hc : c0.toNat + lb.toNat < 2 ^ 64) :
    IntMulC.wCols (H := Model env) t gb kb c0 lb (UInt64.ofNat t0.s.length) n =
      ({ t with s := (t.s ++ (List.range lb.toNat).map fun i =>
        mul (eqTab (vec t.s gb.toNat kb.toNat) (c0.toNat + i))
          (eqPoints ((vec t0.s r1b.toNat n.toNat).map fun x => sqIter x (lb.toNat - 1 - i))
            (vec t0.s r2b.toNat n.toNat))) } : St F) := by
  unfold IntMulC.wCols
  apply pushAll_eq
  intro i hi
  simp only [mul_def, eqIdx_def]
  rw [twistAt_twistTab t0 _ r1b r2b n J _ h1 h2 hl (hp.trans (List.prefix_append _ _))
      (by rw [lb_sub lb i hi]; omega), lb_sub lb i hi, u_addk (by omega), vec_left _ _ _ _ hg]

/-! ## The bit batching's word weights -/

theorem ofNat_j64 (j k : Nat) (h : j + 64 * k < 2 ^ 64) :
    UInt64.ofNat j + 64 * UInt64.ofNat k = UInt64.ofNat (j + 64 * k) := by
  apply UInt64.toNat_inj.1
  have hk : (64 * UInt64.ofNat k).toNat = 64 * k := by
    rw [u_mul (by rw [u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega), u_ofNat (by omega)]; rfl
  rw [u_add (by rw [hk, u_ofNat (by omega)]; omega), hk, u_ofNat (by omega), u_ofNat h]

/-- `Σ_{j < 64} eq(θ, j) v(j)` is the multilinear extension of `v` at `θ`, for six coordinates. -/
theorem sum64_mle (θ : List F) (hθ : θ.length = 6) (v : Nat → F) :
    sumTo (fun j => mul (eqTab θ j) (v j)) 64 = mle v θ := by
  have h := sum_eq_mul_eq_mle θ v
  rw [hθ] at h
  exact h

/-- **`runFold` pushes the word weights of a run.** Word `u < W` gets
`Σ_{j < 64} eq(θ, j) (η coef(j + 64 u))`, `θ` the six entries from `th`, `η` the entry `eb`,
for a coefficient function `cf` that reads, on any extension of the list, the value `c`. The
hypotheses are the Dyn receiver's layout. -/
theorem runFold_eq (t : Tok env) (th eb W : UInt64) (cf : Tok env → UInt64 → Model env) (c : Nat → F)
    (hcf : ∀ pre : List F, ∀ k, k < 64 * W.toNat →
      (cf ({ t with s := t.s ++ pre } : St F) (UInt64.ofNat k) : F) = c k)
    (hth : th.toNat + 6 ≤ t.s.length) (heb : eb.toNat < t.s.length) (hW : 64 * W.toNat < 2 ^ 64) :
    IntMulC.runFold (H := Model env) t th eb W cf =
      ({ t with s := (t.s ++ (List.range W.toNat).map fun u =>
        sumTo (fun j => mul (eqTab (vec t.s th.toNat 6) j) (mul (t.s.getD eb.toNat zero) (c (j + 64 * u)))) 64) } :
        St F) := by
  unfold IntMulC.runFold
  apply pushAll_eq
  intro u hu
  rw [sum_eq]
  simp only [UInt64.reduceToNat]
  apply sumTo_congr
  intro j hj
  simp only [mul_def, eqIdx_def, get_def, UInt64.reduceToNat]
  rw [ofNat_j64 j u (by omega), hcf _ _ (by omega), u_ofNat (by omega), vec_left _ _ _ _ hth,
    getD_left _ _ _ heb]

/-- **`runFold` as multilinear extensions**: word `u`'s weight is `w~_u(θ)` for the word's table
`j ↦ η coef(j + 64 u)` (`Runs.wTab` with `η` the batching power of the run's claim). -/
theorem runFold_mle (t : Tok env) (th eb W : UInt64) (cf : Tok env → UInt64 → Model env) (c : Nat → F)
    (hcf : ∀ pre : List F, ∀ k, k < 64 * W.toNat →
      (cf ({ t with s := t.s ++ pre } : St F) (UInt64.ofNat k) : F) = c k)
    (hth : th.toNat + 6 ≤ t.s.length) (heb : eb.toNat < t.s.length) (hW : 64 * W.toNat < 2 ^ 64) :
    IntMulC.runFold (H := Model env) t th eb W cf =
      ({ t with s := (t.s ++ (List.range W.toNat).map fun u =>
        mle (fun j => mul (t.s.getD eb.toNat zero) (c (j + 64 * u))) (vec t.s th.toNat 6)) } : St F) := by
  rw [runFold_eq t th eb W cf c hcf hth heb hW]
  simp only [sum64_mle _ (vec_length _ _ _)]

/-- `Shape.coefA`'s coefficient of bit `s` of an `a_k`: `eq(ρ_a, s) (g^(u 2^(s + lb - 1)) + 1)`
for `s < la`, zero past. -/
def coefA (g : F) (ρa : List F) (u la lb s : Nat) : F :=
  if s < la then mul (eqTab ρa s) (add (npow g (u * 2 ^ (s + (lb - 1)))) one) else zero

/-- `Shape.coefC`'s coefficient of bit `s` of a `c_j`: `eq(ρ_c, leaf + s) (g^(v 2^s) + 1)` for
`s < lc`, zero past. -/
def coefC (g : F) (ρc : List F) (v lc leaf s : Nat) : F :=
  if s < lc then mul (eqTab ρc (leaf + s)) (add (npow g (v * 2 ^ s)) one) else zero

/-- **`runA` pushes the powers `G_s = g^(u 2^(s + lb - 1))` for `s < la`, then an `a_k`'s word
weights** with `Shape.coefA`'s coefficients, `u` the weight at the statement's words `wo`, `ρ_a`
the `ka` entries from `rb`. `0 < lb` is `IntMulC.planOk`'s `1 ≤ lb` for every product; the
positions are the Dyn receiver's layout. -/
theorem runA_eq (t : Tok env) (th eb rb ka wo la lb W : UInt64) (hlb : 0 < lb.toNat)
    (hth : th.toNat + 6 ≤ t.s.length) (heb : eb.toNat < t.s.length) (hrb : rb.toNat + ka.toNat ≤ t.s.length)
    (hl : t.s.length + la.toNat < 2 ^ 64) (hW : 64 * W.toNat < 2 ^ 64) :
    IntMulC.runA (H := Model env) t th eb rb ka wo la lb W =
      ({ t with s := (t.s ++ (List.range la.toNat).map (fun s => npow env.g (weight env wo * 2 ^ (s + (lb.toNat - 1))))
        ++ (List.range W.toNat).map fun u => sumTo (fun j => mul (eqTab (vec t.s th.toNat 6) j)
          (mul (t.s.getD eb.toNat zero)
            (coefA env.g (vec t.s rb.toNat ka.toNat) (weight env wo) la.toNat lb.toNat (j + 64 * u)))) 64) } :
        St F) := by
  unfold IntMulC.runA
  dsimp only
  have hl1 : (lb - 1).toNat = lb.toNat - 1 := u_sub (by simp; omega)
  have hpow : ∀ s, sqIter (IntMulC.Ops.frob (IntMulC.Ops.gpow wo) (lb - 1) : Model env) s =
      npow env.g (weight env wo * 2 ^ (s + (lb.toNat - 1))) := by
    intro s
    rw [frob_def, gpow_def, hl1, sqIter_add, sqIter_npow, Nat.add_comm]
  rw [powTab_eq t _ la hl]
  simp only [hpow]
  rw [runFold_eq _ th eb W _ (coefA env.g (vec t.s rb.toNat ka.toNat) (weight env wo) la.toNat lb.toNat)]
  · simp only [List.append_assoc, vec_left _ _ _ _ hth, getD_left _ _ _ heb]
  · intro pre k hk
    simp only [len_def]
    unfold coefA
    by_cases hkl : k < la.toNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [u_lt la k (by omega)]; exact hkl)), ite_eq_left_of_eq_true _ _ (eq_true hkl)]
      simp only [mul_def, add_def, eqIdx_def, get_def, one_def]
      rw [u_ofNat (by omega), u_add (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega), u_ofNat (by omega),
        u_ofNat (by omega), List.append_assoc, vec_left _ _ _ _ hrb, getD_mid, getD_left _ _ _ (by simp; omega),
        getD_range_map _ _ _ hkl]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [u_lt la k (by omega)]; exact hkl)), ite_eq_right_of_eq_false _ _ (eq_false hkl)]
      rfl
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · exact hW

/-- **`runB` pushes a `b_k`'s word weights**: bit `s` has the coefficient of the entry `wb + s`
for `s < lb` (the `W_(c0+s)(r2)` that `wCols` pushed) and zero past. The positions are the Dyn
receiver's layout. -/
theorem runB_eq (t : Tok env) (th eb wb lb W : UInt64) (hth : th.toNat + 6 ≤ t.s.length)
    (heb : eb.toNat < t.s.length) (hwb : wb.toNat + lb.toNat ≤ t.s.length) (hL : t.s.length < 2 ^ 64)
    (hW : 64 * W.toNat < 2 ^ 64) :
    IntMulC.runB (H := Model env) t th eb wb lb W =
      ({ t with s := (t.s ++ (List.range W.toNat).map fun u => sumTo (fun j => mul (eqTab (vec t.s th.toNat 6) j)
          (mul (t.s.getD eb.toNat zero)
            (if j + 64 * u < lb.toNat then t.s.getD (wb.toNat + (j + 64 * u)) zero else zero))) 64) } : St F) := by
  unfold IntMulC.runB
  rw [runFold_eq _ th eb W _ (fun s => if s < lb.toNat then t.s.getD (wb.toNat + s) zero else zero) _ hth heb hW]
  intro pre k hk
  by_cases hkl : k < lb.toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [u_lt lb k (by omega)]; exact hkl)), ite_eq_left_of_eq_true _ _ (eq_true hkl)]
    simp only [get_def]
    rw [u_addk (by omega), getD_left _ _ _ (by omega)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [u_lt lb k (by omega)]; exact hkl)), ite_eq_right_of_eq_false _ _ (eq_false hkl)]
    rfl

/-- **`runC` pushes the powers `H_s = g^(v 2^s)` for `s < lc`, then a linear run's word
weights** with `Shape.coefC`'s coefficients, `v` the weight at the statement's words `wo`, `ρ_c`
the `kc` entries from `rb`. The positions are the Dyn receiver's layout. -/
theorem runC_eq (t : Tok env) (th eb rb kc wo leaf lc W : UInt64)
    (hth : th.toNat + 6 ≤ t.s.length) (heb : eb.toNat < t.s.length) (hrb : rb.toNat + kc.toNat ≤ t.s.length)
    (hl : t.s.length + lc.toNat < 2 ^ 64) (hleaf : leaf.toNat + lc.toNat < 2 ^ 64) (hW : 64 * W.toNat < 2 ^ 64) :
    IntMulC.runC (H := Model env) t th eb rb kc wo leaf lc W =
      ({ t with s := (t.s ++ (List.range lc.toNat).map (fun s => npow env.g (weight env wo * 2 ^ s))
        ++ (List.range W.toNat).map fun u => sumTo (fun j => mul (eqTab (vec t.s th.toNat 6) j)
          (mul (t.s.getD eb.toNat zero)
            (coefC env.g (vec t.s rb.toNat kc.toNat) (weight env wo) lc.toNat leaf.toNat (j + 64 * u)))) 64) } :
        St F) := by
  unfold IntMulC.runC
  dsimp only
  rw [powTab_eq t _ lc hl]
  simp only [gpow_def, sqIter_npow]
  rw [runFold_eq _ th eb W _ (coefC env.g (vec t.s rb.toNat kc.toNat) (weight env wo) lc.toNat leaf.toNat)]
  · simp only [List.append_assoc, vec_left _ _ _ _ hth, getD_left _ _ _ heb]
  · intro pre k hk
    simp only [len_def]
    unfold coefC
    by_cases hkl : k < lc.toNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [u_lt lc k (by omega)]; exact hkl)), ite_eq_left_of_eq_true _ _ (eq_true hkl)]
      simp only [mul_def, add_def, eqIdx_def, get_def, one_def]
      rw [u_addk (by omega), u_add (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega), u_ofNat (by omega),
        u_ofNat (by omega), List.append_assoc, vec_left _ _ _ _ hrb, getD_mid, getD_left _ _ _ (by simp; omega),
        getD_range_map _ _ _ hkl]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [u_lt lc k (by omega)]; exact hkl)), ite_eq_right_of_eq_false _ _ (eq_false hkl)]
      rfl
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · exact hW

/-! ## The basis folds and the mask word weights -/

/-- Basis fold `(j, u)`: `Σ_{j' < 64} eq(θ, j') basis(64 u + j')^(2^j)`. -/
def basisFold (env : Env F) (θ : List F) (j u : Nat) : F :=
  sumTo (fun j' => mul (eqTab θ j') (sqIter (env.basis (64 * u + j')) j)) 64

/-- **`basisTab` pushes the basis folds**: for `j < J` and `u < d`, entry `d j + u` of what it
appends is `basisFold θ j u`, `θ` the six entries from `th`. The position of `θ` is the Dyn
receiver's layout. -/
theorem basisTab_eq (t : Tok env) (th d J : UInt64) (hd : d.toNat ≤ 5) (hth : th.toNat + 6 ≤ t.s.length) :
    IntMulC.basisTab (H := Model env) t th d J =
      ({ t with s := (t.s ++ (List.range J.toNat).flatMap fun j =>
        (List.range d.toNat).map (basisFold env (vec t.s th.toNat 6) j)) } : St F) := by
  unfold IntMulC.basisTab
  apply loop_blocks
  intro k hk
  have hJ := J.toNat_lt
  rw [pushAll_eq _ d _ (basisFold env (vec t.s th.toNat 6) k)]
  · rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton]
    simp only [List.append_assoc]
  · intro u hu
    rw [sum_eq]
    simp only [UInt64.reduceToNat]
    apply sumTo_congr
    intro j hj
    have h64 : (64 * UInt64.ofNat u + UInt64.ofNat j).toNat = 64 * u + j := by
      rw [UInt64.add_comm, ofNat_j64 j u (by omega), u_ofNat (by omega), Nat.add_comm]
    simp only [mul_def, eqIdx_def, basis_def, UInt64.reduceToNat]
    rw [h64, u_ofNat (by omega), u_ofNat (by omega), List.append_assoc, vec_left _ _ _ _ hth]

theorem basisTab_getD (t : Tok env) (th d J : UInt64) (hd : d.toNat ≤ 5) (hth : th.toNat + 6 ≤ t.s.length)
    (j u : Nat) (hj : j < J.toNat) (hu : u < d.toNat) :
    (IntMulC.basisTab (H := Model env) t th d J).s.getD (t.s.length + d.toNat * j + u) zero =
      basisFold env (vec t.s th.toNat 6) j u := by
  rw [basisTab_eq t th d J hd hth, Nat.add_assoc, getD_mid, Nat.mul_comm,
    flatMap_getD _ d.toNat (fun _ => by simp) _ _ _ hj hu, getD_range_map _ _ _ hu]

theorem basisTab_length (t : Tok env) (th d J : UInt64) (hd : d.toNat ≤ 5) (hth : th.toNat + 6 ≤ t.s.length) :
    (IntMulC.basisTab (H := Model env) t th d J).s.length = t.s.length + J.toNat * d.toNat := by
  rw [basisTab_eq t th d J hd hth, List.length_append, flatMap_length _ d.toNat (fun _ => by simp)]

/-- **`maskCols` pushes the mask word weights**: for column `c0 + i` (`i < lb`) and `u < d`,
`η_A eq(ρ_v, i0 + i) bt(0, u) + η_C eq(γ, c0 + i) bt(lb - 1 - i, u)`, `bt(j, u)` the entry
`bt + d j + u`, `η_A`, `η_C` the entries `eA`, `eC`, `ρ_v`, `γ` the `kv`, `kb` entries from `rb`,
`gb`. The positions are the Dyn receiver's layout. -/
theorem maskCols_eq (t : Tok env) (bt d eA eC rb kv i0 gb kb c0 lb : UInt64)
    (heA : eA.toNat < t.s.length) (heC : eC.toNat < t.s.length) (hrb : rb.toNat + kv.toNat ≤ t.s.length)
    (hgb : gb.toNat + kb.toNat ≤ t.s.length) (hbt : bt.toNat + d.toNat * lb.toNat ≤ t.s.length)
    (hL : t.s.length < 2 ^ 64) (hi0 : i0.toNat + lb.toNat < 2 ^ 64) (hc0 : c0.toNat + lb.toNat < 2 ^ 64) :
    IntMulC.maskCols (H := Model env) t bt d eA eC rb kv i0 gb kb c0 lb =
      ({ t with s := (t.s ++ (List.range lb.toNat).flatMap fun i => (List.range d.toNat).map fun u =>
        add (mul (mul (t.s.getD eA.toNat zero) (eqTab (vec t.s rb.toNat kv.toNat) (i0.toNat + i)))
            (t.s.getD (bt.toNat + u) zero))
          (mul (mul (t.s.getD eC.toNat zero) (eqTab (vec t.s gb.toNat kb.toNat) (c0.toNat + i)))
            (t.s.getD (bt.toNat + d.toNat * (lb.toNat - 1 - i) + u) zero))) } : St F) := by
  unfold IntMulC.maskCols
  apply loop_blocks
  intro k hk
  rw [pushAll_eq _ d _ (fun u =>
      add (mul (mul (t.s.getD eA.toNat zero) (eqTab (vec t.s rb.toNat kv.toNat) (i0.toNat + k)))
          (t.s.getD (bt.toNat + u) zero))
        (mul (mul (t.s.getD eC.toNat zero) (eqTab (vec t.s gb.toNat kb.toNat) (c0.toNat + k)))
          (t.s.getD (bt.toNat + d.toNat * (lb.toNat - 1 - k) + u) zero)))]
  · rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton]
    simp only [List.append_assoc]
  · intro u hu
    have hq := lb_sub lb k hk
    have hdl : d.toNat * (lb.toNat - 1 - k) ≤ d.toNat * lb.toNat := Nat.mul_le_mul_left _ (by omega)
    have hdl' : d.toNat * (lb.toNat - 1 - k) + d.toNat ≤ d.toNat * lb.toNat := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have h5 : (d * (lb - 1 - UInt64.ofNat k)).toNat = d.toNat * (lb.toNat - 1 - k) := by
      rw [u_mul (by rw [hq]; omega), hq]
    have hp2 : (bt + d * (lb - 1 - UInt64.ofNat k) + UInt64.ofNat u).toNat = bt.toNat + d.toNat * (lb.toNat - 1 - k) + u := by
      rw [u_addk (by rw [u_add (by rw [h5]; omega), h5]; omega), u_add (by rw [h5]; omega), h5]
    simp only [mul_def, add_def, eqIdx_def, get_def]
    rw [hp2, u_addk (by omega), u_addk (by omega), u_addk (by omega), List.append_assoc,
      vec_left _ _ _ _ hrb, vec_left _ _ _ _ hgb, getD_left _ _ _ heA, getD_left _ _ _ heC,
      getD_left _ _ _ (by omega), getD_left _ _ _ (by omega)]

omit [LawfulCommRing F] in
theorem flatMap_range_congr {B B' : Nat → List F} : ∀ m, (∀ i, i < m → B i = B' i) →
    (List.range m).flatMap B = (List.range m).flatMap B'
  | 0, _ => rfl
  | m + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, flatMap_range_congr m (fun i hi => h i (by omega)),
      List.flatMap_singleton, List.flatMap_singleton, h m (by omega)]

theorem sumTo_cmul (c : F) (f : Nat → F) : ∀ n, mul c (sumTo f n) = sumTo (fun i => mul c (f i)) n
  | 0 => LawfulCommRing.mul_zero c
  | n + 1 => by
    show mul c (add (sumTo f n) (f n)) = add (sumTo _ n) (mul c (f n))
    rw [left_distrib, sumTo_cmul c f n]

theorem mask_term (a e : F) (θ : List F) (b : Nat → F) :
    mul (mul a e) (sumTo (fun j => mul (eqTab θ j) (b j)) 64) =
      sumTo (fun j => mul (eqTab θ j) (mul a (mul e (b j)))) 64 := by
  rw [sumTo_cmul]
  apply sumTo_congr
  intro j _
  rw [mul_left_comm' (mul a e), mul_assoc]

/-- **`maskCols` after `basisTab`: the mask word weights of `Plan.maskRuns`.** On any list that
extends `basisTab`'s output at `t0` (the folds at `θ`), word `u` of column `c0 + i` is
`Σ_{j < 64} eq(θ, j) η_A (eq(ρ_v, i0 + i) basis(j + 64 u)) + Σ_{j < 64} eq(θ, j) η_C
(eq(γ, c0 + i) basis(j + 64 u)^(2^(lb-1-i)))`: run `2c`'s and run `2c + 1`'s word weights with
`Plan.maskRuns`' coefficients. `lb ≤ J` and the positions are the Dyn receiver's layout. -/
theorem maskCols_basisTab (t0 t : Tok env) (th d J eA eC rb kv i0 gb kb c0 lb : UInt64) (hd : d.toNat ≤ 5)
    (hth : th.toNat + 6 ≤ t0.s.length) (hp : (IntMulC.basisTab (H := Model env) t0 th d J).s <+: t.s)
    (hlb : lb.toNat ≤ J.toNat)
    (heA : eA.toNat < t.s.length) (heC : eC.toNat < t.s.length) (hrb : rb.toNat + kv.toNat ≤ t.s.length)
    (hgb : gb.toNat + kb.toNat ≤ t.s.length) (hL : t.s.length < 2 ^ 64) (hi0 : i0.toNat + lb.toNat < 2 ^ 64)
    (hc0 : c0.toNat + lb.toNat < 2 ^ 64) :
    IntMulC.maskCols (H := Model env) t (UInt64.ofNat t0.s.length) d eA eC rb kv i0 gb kb c0 lb =
      ({ t with s := (t.s ++ (List.range lb.toNat).flatMap fun i => (List.range d.toNat).map fun u =>
        add (sumTo (fun j => mul (eqTab (vec t0.s th.toNat 6) j) (mul (t.s.getD eA.toNat zero)
              (mul (eqTab (vec t.s rb.toNat kv.toNat) (i0.toNat + i)) (env.basis (j + 64 * u))))) 64)
          (sumTo (fun j => mul (eqTab (vec t0.s th.toNat 6) j) (mul (t.s.getD eC.toNat zero)
              (mul (eqTab (vec t.s gb.toNat kb.toNat) (c0.toNat + i))
                (sqIter (env.basis (j + 64 * u)) (lb.toNat - 1 - i))))) 64)) } : St F) := by
  obtain ⟨rest, hrest⟩ := hp
  have hlen := basisTab_length t0 th d J hd hth
  have hlt : t0.s.length < 2 ^ 64 := by
    have := congrArg List.length hrest; rw [List.length_append, hlen] at this; omega
  have hread : ∀ j u, j < J.toNat → u < d.toNat →
      t.s.getD (t0.s.length + d.toNat * j + u) zero = basisFold env (vec t0.s th.toNat 6) j u := by
    intro j u hj hu
    have hju : d.toNat * j + u < J.toNat * d.toNat := by
      have : d.toNat * (j + 1) ≤ d.toNat * J.toNat := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at this; rw [Nat.mul_comm J.toNat]; omega
    rw [← hrest, getD_left _ _ _ (by rw [hlen]; omega), basisTab_getD t0 th d J hd hth j u hj hu]
  have hdJ : d.toNat * lb.toNat ≤ J.toNat * d.toNat := by
    rw [Nat.mul_comm J.toNat]; exact Nat.mul_le_mul_left _ hlb
  rw [maskCols_eq t _ d eA eC rb kv i0 gb kb c0 lb heA heC hrb hgb
    (by rw [u_ofNat hlt]; have := congrArg List.length hrest; rw [List.length_append, hlen] at this; omega)
    hL hi0 hc0, u_ofNat hlt]
  congr 2
  apply flatMap_range_congr
  intro i hi
  apply List.map_congr_left
  intro u hu
  have hu' := List.mem_range.1 hu
  have r0 := hread 0 u (by omega) hu'
  have r1 := hread (lb.toNat - 1 - i) u (by omega) hu'
  rw [Nat.mul_zero, Nat.add_zero] at r0
  rw [r0, r1]
  unfold basisFold
  rw [mask_term, mask_term]
  congr 1
  · apply sumTo_congr; intro j _; rw [Nat.add_comm (64 * u) j]; rfl
  · apply sumTo_congr; intro j _; rw [Nat.add_comm (64 * u) j]

/-! ## The gathers -/

/-- **`gatherListed` pushes one run's part of `Ω~(ρ_w)` over listed rows**:
`Σ_{u < W} w_u Σ_{x < count} eq(r, x) eq(ρ_w, word(rat + x stride + off + u))`, `ρ_w` the `m`
entries from `rw`, `r` the `nr` from `xb`, `w` the `W` from `wb`; word addresses are computed in
`UInt64`, as the statement's words are addressed. The bound on `wb + W` is the Dyn receiver's
layout. -/
theorem gatherListed_eq (t : Tok env) (rw m xb nr count rat stride off W wb : UInt64)
    (hwb : wb.toNat + W.toNat < 2 ^ 64) :
    IntMulC.gatherListed (H := Model env) t rw m xb nr count rat stride off W wb =
      ({ t with s := (t.s ++ [sumTo (fun u => mul (t.s.getD (wb.toNat + u) zero)
        (sumTo (fun x => mul (eqTab (vec t.s xb.toNat nr.toNat) x)
          (eqTab (vec t.s rw.toNat m.toNat)
            (env.w (rat + UInt64.ofNat x * stride + off + UInt64.ofNat u)).toNat)) count.toNat)) W.toNat]) } :
        St F) := by
  unfold IntMulC.gatherListed
  rw [push_def, sum_eq]
  congr 3
  apply sumTo_congr
  intro u hu
  simp only [mul_def, get_def, sum_eq, eqIdx_def, word_def]
  rw [u_addk (by omega)]
  congr 1
  apply sumTo_congr
  intro x hx
  rw [u_ofNat (by have := count.toNat_lt; omega)]

/-- **`maskGather` pushes `Σ_{w < cnt} m_w eq(ρ_m, w)`**, `ρ_m` the `mm` entries from `rm`, `m`
the `cnt` from `wm`. The bound on `wm + cnt` is the Dyn receiver's layout. -/
theorem maskGather_eq (t : Tok env) (rm mm wm cnt : UInt64) (hwm : wm.toNat + cnt.toNat < 2 ^ 64) :
    IntMulC.maskGather (H := Model env) t rm mm wm cnt =
      ({ t with s := t.s ++ [sumTo (fun w => mul (t.s.getD (wm.toNat + w) zero)
        (eqTab (vec t.s rm.toNat mm.toNat) w)) cnt.toNat] } : St F) := by
  unfold IntMulC.maskGather
  rw [push_def, sum_eq]
  congr 3
  apply sumTo_congr
  intro w hw
  simp only [mul_def, get_def, eqIdx_def]
  rw [u_addk (by omega), u_ofNat (by omega)]

/-- `tmpl(p, off + u)`: the statement's word `tat + p rowW + off + u`. -/
def tmpl (env : Env F) (tat rowW off : UInt64) (p u : Nat) : Nat :=
  (env.w (tat + UInt64.ofNat p * rowW + off + UInt64.ofNat u)).toNat

/-- **`gatherStrided` pushes its closed form**:
`eq(high, hi) eq_points(r_lo, mid) Σ_{p < P} eq(r_hi, p) Σ_{u < W} w_u eq(lo, tmpl(p, off + u))`,
with `ρ_w = (lo, mid, high)` the `s`, `i`, `m - s - i` entries from `rw` and `r = (r_lo, r_hi)`
the `i`, `nr - i` entries from `xb`. `s + i ≤ m` and `i ≤ nr` are checked by `IntMulC.planOk`
(`nr` is the row point's `n`); the position bounds are the Dyn receiver's layout. -/
theorem gatherStrided_eq (t : Tok env) (rw m s i hi xb nr P tat rowW off W wb : UInt64)
    (hsi : s.toNat + i.toNat ≤ m.toNat) (hin : i.toNat ≤ nr.toNat) (hrw : rw.toNat + m.toNat < 2 ^ 64)
    (hxb : xb.toNat + nr.toNat < 2 ^ 64) (hwb : wb.toNat + W.toNat < 2 ^ 64) :
    IntMulC.gatherStrided (H := Model env) t rw m s i hi xb nr P tat rowW off W wb =
      ({ t with s := (t.s ++ [mul (mul (eqTab (vec t.s (rw.toNat + s.toNat + i.toNat) (m.toNat - s.toNat - i.toNat))
            hi.toNat) (eqPoints (vec t.s xb.toNat i.toNat) (vec t.s (rw.toNat + s.toNat) i.toNat)))
        (sumTo (fun p => mul (eqTab (vec t.s (xb.toNat + i.toNat) (nr.toNat - i.toNat)) p)
          (sumTo (fun u => mul (t.s.getD (wb.toNat + u) zero)
            (eqTab (vec t.s rw.toNat s.toNat) (tmpl env tat rowW off p u))) W.toNat)) P.toNat)]) } : St F) := by
  unfold IntMulC.gatherStrided
  have e1 : (rw + s).toNat = rw.toNat + s.toNat := u_add (by omega)
  have e2 : (rw + s + i).toNat = rw.toNat + s.toNat + i.toNat := by rw [u_add (by rw [e1]; omega), e1]
  have e3 : (m - s - i).toNat = m.toNat - s.toNat - i.toNat := by
    rw [u_sub (by rw [u_sub (by omega)]; omega), u_sub (by omega)]
  have e4 : (xb + i).toNat = xb.toNat + i.toNat := u_add (by omega)
  have e5 : (nr - i).toNat = nr.toNat - i.toNat := u_sub hin
  rw [push_def, eqPts_eq _ _ _ _ (by omega) (by rw [e1]; omega), sum_eq]
  simp only [mul_def, eqIdx_def, get_def, word_def, e1, e2, e3, e4, e5, sum_eq]
  congr 4
  apply sumTo_congr
  intro p hp
  rw [u_ofNat (by have := P.toNat_lt; omega)]
  congr 1
  apply sumTo_congr
  intro u hu
  rw [u_addk (by omega)]
  rfl

/-- `eq` at a concatenated point: `eq(a ++ b, x + 2^|a| y) = eq(a, x) eq(b, y)` for `x < 2^|a|`. -/
theorem eqTab_split : ∀ (a b : List F) (x y : Nat), x < 2 ^ a.length →
    eqTab (a ++ b) (x + 2 ^ a.length * y) = mul (eqTab a x) (eqTab b y)
  | [], b, x, y, hx => by
    have : x = 0 := by simp at hx; omega
    subst this
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact (one_mul _).symm
  | r :: as, b, x, y, hx => by
    rw [List.length_cons, Nat.pow_succ] at hx
    have ih := eqTab_split as b (x / 2) y (by omega)
    have e1 : (x + 2 ^ (r :: as).length * y) % 2 = x % 2 := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ as.length) 2, Nat.mul_assoc]; omega
    have e2 : (x + 2 ^ (r :: as).length * y) / 2 = x / 2 + 2 ^ as.length * y := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ as.length) 2, Nat.mul_assoc]; omega
    show mul (if (x + 2 ^ (r :: as).length * y) % 2 = 1 then r else sub one r)
        (eqTab (as ++ b) ((x + 2 ^ (r :: as).length * y) / 2)) =
      mul (mul (if x % 2 = 1 then r else sub one r) (eqTab as (x / 2))) (eqTab b y)
    rw [e1, e2, ih, mul_assoc]

theorem ac1 (w L M Hh : F) : mul w (mul L (mul M Hh)) = mul (mul M Hh) (mul w L) := by
  rw [← mul_assoc w L, mul_comm (mul w L)]

theorem ac2 (A B M Hh S : F) : mul (mul A B) (mul (mul M Hh) S) = mul (mul Hh (mul B S)) (mul A M) := by
  rw [mul_comm M Hh, mul_assoc Hh M S, mul_assoc A B, mul_left_comm' B Hh, mul_left_comm' A Hh, mul_assoc Hh,
    mul_comm (mul B S) (mul A M), mul_left_comm' B M, mul_assoc A M, mul_left_comm' M B, mul_left_comm' A B]

theorem ac3 (Hh B S E : F) : mul (mul Hh (mul B S)) E = mul (mul Hh E) (mul B S) := by
  rw [mul_assoc Hh (mul B S) E, mul_comm (mul B S) E, ← mul_assoc]

/-- The strided gather's closed form is the sum over its rows: with `r = r_lo ++ r_hi` and
`ρ_w = lo ++ mid ++ high` (`|r_lo| = |mid| = i`, `|lo| = s`) and every template word below
`2^s`, `eq(high, hi) eq_points(r_lo, mid) Σ_p eq(r_hi, p) Σ_u w_u eq(lo, tmpl(p, u))` is
`Σ_{p < P} Σ_{x < 2^i} eq(r, p 2^i + x) Σ_{u < W} w_u eq(ρ_w, hi 2^(s+i) + x 2^s + tmpl(p, u))`. -/
theorem strided_rows (rlo rhi lo mid high : List F) (i s hi P W : Nat) (w : Nat → F) (tm : Nat → Nat → Nat)
    (hrlo : rlo.length = i) (hmid : mid.length = i) (hlo : lo.length = s)
    (htm : ∀ p, p < P → ∀ u, u < W → tm p u < 2 ^ s) :
    mul (mul (eqTab high hi) (eqPoints rlo mid))
        (sumTo (fun p => mul (eqTab rhi p) (sumTo (fun u => mul (w u) (eqTab lo (tm p u))) W)) P) =
      sumTo (fun p => sumTo (fun x => mul (eqTab (rlo ++ rhi) (p * 2 ^ i + x))
        (sumTo (fun u => mul (w u) (eqTab (lo ++ (mid ++ high)) (hi * 2 ^ (s + i) + x * 2 ^ s + tm p u))) W))
          (2 ^ i)) P := by
  have hEP : sumTo (fun x => mul (eqTab rlo x) (eqTab mid x)) (2 ^ i) = eqPoints rlo mid := by
    have h := sum_eq_mul_eq_mle mid (eqTab rlo)
    rw [mle_eqTab rlo mid (by rw [hrlo, hmid]), hmid] at h
    rw [← h]
    exact sumTo_congr _ fun x _ => mul_comm _ _
  rw [sumTo_cmul]
  apply sumTo_congr
  intro p hp
  have hx : ∀ x, x < 2 ^ i →
      mul (eqTab (rlo ++ rhi) (p * 2 ^ i + x))
        (sumTo (fun u => mul (w u) (eqTab (lo ++ (mid ++ high)) (hi * 2 ^ (s + i) + x * 2 ^ s + tm p u))) W) =
      mul (mul (eqTab high hi) (mul (eqTab rhi p) (sumTo (fun u => mul (w u) (eqTab lo (tm p u))) W)))
        (mul (eqTab rlo x) (eqTab mid x)) := by
    intro x hxi
    rw [show p * 2 ^ i + x = x + 2 ^ rlo.length * p by rw [hrlo, Nat.mul_comm, Nat.add_comm],
      eqTab_split rlo rhi x p (by rw [hrlo]; exact hxi)]
    have hu : sumTo (fun u => mul (w u) (eqTab (lo ++ (mid ++ high)) (hi * 2 ^ (s + i) + x * 2 ^ s + tm p u))) W =
        mul (mul (eqTab mid x) (eqTab high hi)) (sumTo (fun u => mul (w u) (eqTab lo (tm p u))) W) := by
      rw [sumTo_cmul]
      apply sumTo_congr
      intro u hu'
      have hidx : hi * 2 ^ (s + i) + x * 2 ^ s + tm p u = tm p u + 2 ^ lo.length * (x + 2 ^ mid.length * hi) := by
        rw [hlo, hmid, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm (2 ^ (s + i)) hi,
          Nat.mul_comm (2 ^ s) x]
        omega
      rw [hidx, eqTab_split lo _ _ _ (by rw [hlo]; exact htm p hp u hu'),
        eqTab_split mid high x hi (by rw [hmid]; exact hxi), ac1]
    rw [hu, ac2]
  refine Eq.symm ((sumTo_congr _ hx).trans ?_)
  rw [← sumTo_cmul, hEP, ac3]

/-- **`gatherStrided` pushes the sum over its rows**: `Σ_{p < P} Σ_{x < 2^i} eq(r, p 2^i + x)
Σ_{u < W} w_u eq(ρ_w, hi 2^(s+i) + x 2^s + tmpl(p, off + u))`, `r` the `nr` entries from `xb`,
`ρ_w` the `m` from `rw`, `w` the `W` from `wb`. `IntMulC.planOk` checks every template word
`tat + w`, `w < P rowW`, below `2^s` (which covers `htm` when `off + u < rowW`, the run's word
layout), `s + i ≤ m` and `i ≤ nr`; the position bounds are the Dyn receiver's layout. -/
theorem gatherStrided_rows (t : Tok env) (rw m s i hi xb nr P tat rowW off W wb : UInt64)
    (hsi : s.toNat + i.toNat ≤ m.toNat) (hin : i.toNat ≤ nr.toNat) (hrw : rw.toNat + m.toNat < 2 ^ 64)
    (hxb : xb.toNat + nr.toNat < 2 ^ 64) (hwb : wb.toNat + W.toNat < 2 ^ 64)
    (htm : ∀ p, p < P.toNat → ∀ u, u < W.toNat → tmpl env tat rowW off p u < 2 ^ s.toNat) :
    IntMulC.gatherStrided (H := Model env) t rw m s i hi xb nr P tat rowW off W wb =
      ({ t with s := (t.s ++ [sumTo (fun p => sumTo (fun x =>
          mul (eqTab (vec t.s xb.toNat nr.toNat) (p * 2 ^ i.toNat + x))
            (sumTo (fun u => mul (t.s.getD (wb.toNat + u) zero)
              (eqTab (vec t.s rw.toNat m.toNat)
                (hi.toNat * 2 ^ (s.toNat + i.toNat) + x * 2 ^ s.toNat + tmpl env tat rowW off p u))) W.toNat))
          (2 ^ i.toNat)) P.toNat]) } : St F) := by
  have hr : vec t.s xb.toNat nr.toNat = vec t.s xb.toNat i.toNat ++ vec t.s (xb.toNat + i.toNat) (nr.toNat - i.toNat) := by
    rw [← vec_add, Nat.add_sub_cancel' hin]
  have hρ : vec t.s rw.toNat m.toNat = vec t.s rw.toNat s.toNat ++ (vec t.s (rw.toNat + s.toNat) i.toNat ++
      vec t.s (rw.toNat + s.toNat + i.toNat) (m.toNat - s.toNat - i.toNat)) := by
    rw [← vec_add, ← vec_add, show s.toNat + (i.toNat + (m.toNat - s.toNat - i.toNat)) = m.toNat by omega]
  rw [gatherStrided_eq t rw m s i hi xb nr P tat rowW off W wb hsi hin hrw hxb hwb, hr, hρ,
    strided_rows _ _ _ _ _ i.toNat s.toNat hi.toNat P.toNat W.toNat _ _ (vec_length _ _ _) (vec_length _ _ _)
      (vec_length _ _ _) htm]

end kernels

#assert_std_axioms loop_eq sum_eq pushAll_eq loop_blocks top_eq eqFrom_eq foldr_eqPoints eqPts_eq colFold_eq
  frobSum_eq sqIter_add sqIter_npow powTab_eq twistTab_eq twistTab_getD twistAt_twistTab wCols_twistTab
  runFold_eq runFold_mle sum64_mle runA_eq runB_eq runC_eq basisTab_eq basisTab_getD maskCols_eq
  maskCols_basisTab gatherListed_eq maskGather_eq gatherStrided_eq eqTab_split strided_rows gatherStrided_rows

end Dsig.Verifier.IntMulCSound
