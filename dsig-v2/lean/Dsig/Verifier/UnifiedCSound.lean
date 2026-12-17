import Dsig.Verifier.UnifiedC
import Dsig.Verifier.UnifiedDyn

/-! # The compiled sum-check kernels of `UnifiedStepCo` against `Dsig.Spine.Sumcheck`

`Dsig.Verifier.UnifiedC` is the scalar code of the proof-dependent part of
`UnifiedStepCo::verify_with`; its operations act on handles and on tokens of a
scratch list. Here they act on a commutative ring `F` itself and on a state
`St` (`Model`, `Tok`): the field operations, `inv` and `node` of the
environment, the zero test as equality with zero, the scratch list with
`push` appending and `get` reading an entry (zero past the end), `recv`
appending the next value of the prover's stream `rs` and `draw` the next of
the challenge stream `ch`, and `assertZero` conjoining `h = 0` to the
state's verdict. That the Rust operations compute these (products and sums
of `GF(2^320)`, `Field::inverse`, `domain_node`, the transcript's absorb and
draw in this order, a list that refuses a stale token) is outside the
proof, as in `Dsig.Verifier.WiringCSound`.

The kernels equal their `Dsig.Spine.Sumcheck` functions for every input:

* `eqVec_eq`: `eqVec` is `Sumcheck.eqEval` of the two vectors it reads.
* `cubicRounds_eq`: `cubicRounds` appends `cubicTail` (per round the three
  received values, the challenge and the reduced claim) and its last entry
  is the claim `Sumcheck.verifyRounds` at degree three returns for the
  messages it received, at the challenges it drew (`cubicRounds_verify`).
* `quadRounds_eq`, `quadRounds_verify`: the same for `Sumcheck.verifyQuad`.
* `interpK_eq`, `layerRhsK_eq`: `interpK` is `Radix4FftGkr.interp` against
  a step's basis and `layerRhsK` is `Radix4FftGkr.layerRhs`, the right side
  of an FFT-GKR layer's final check, with `tw` and `basis` the embedded
  twiddles and bases of `Subspaces::coset`.
* `quartRounds_eq`, `quartRounds_chain`: `quartRounds` appends `quartTail`
  and its last entry is `Radix4FftGkr.chain` of the claim through the
  messages it received at the challenges it drew: the rounds of one FFT-GKR
  layer.

Each needs the scratch list to stay below `2 ^ 64` entries.
-/

namespace Dsig.Verifier.UnifiedCSound

open Dsig.Verifier.UnifiedC Lean.Grind Dsig.Spine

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

/-- A loop from zero is the fold over its indices. -/
theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-- `f` applied `m` times, innermost first. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | m + 1, a => iter f m (f a)

/-- A loop whose body ignores the index is an iteration. -/
theorem loop_iter {α : Type} (n : UInt64) (f : α → α) (acc : α) :
    loop n (fun a _ => f a) 0 acc = iter f n.toNat acc := by
  rw [loop_eq]
  generalize n.toNat = m
  induction m generalizing acc with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ih]
    rfl

/-! ## The model -/

variable {F : Type} [CommRing F] [DecidableEq F]

/-- The environment of an evaluation: the interpolation nodes, the inverse, the statement's
    words, the prover's values in the order they are received and the challenges in the order
    they are drawn. -/
structure Env (F : Type) where
  node : Nat → F
  inv : F → F
  /-- The embedding of `GF(2^64)` (`BinExt::from_gf64`). -/
  emb : Dsig.BinField.GF2_64 → F
  w : UInt64 → UInt64
  rs : Nat → F
  ch : Nat → F
  /-- The static values at a list of coordinates: the public target and the table weight
      (`UnifiedDyn.dyn`'s `c` and `w`). -/
  corr : List F → F
  wt : List F → F

/-- The state of an evaluation: the scratch list, the number of values received and of
    challenges drawn, and whether every `assertZero` so far held. -/
structure St (F : Type) where
  s : List F
  i : Nat
  j : Nat
  ok : Bool

/-- Field elements of the model: `F`, with the operations of `env`. -/
abbrev Model (_ : Env F) : Type := F

/-- Tokens of the model: states. -/
abbrev Tok (_ : Env F) : Type := St F

variable (env : Env F)

instance model : Ops (Model env) (Tok env) where
  mul a b := a * b
  add a b := a + b
  sub a b := a - b
  zero := 0
  one := 1
  inv := env.inv
  node k := env.node k.toNat
  word := env.w
  push t h := { t with s := t.s ++ [h] }
  get t k := t.s.getD k.toNat 0
  len t := UInt64.ofNat t.s.length
  isZero h := decide (h = 0)
  recv t := { t with s := t.s ++ [env.rs t.i], i := t.i + 1 }
  draw t := { t with s := t.s ++ [env.ch t.j], j := t.j + 1 }
  assertZero t h := { t with ok := t.ok && decide (h = 0) }
  tw d0 n step i := env.emb (BinPcsVerify.twiddle (BinPcsVerify.twBases d0.toNat n.toNat) step.toNat i.toNat)
  basis d0 n step u :=
    ((Radix4FftGkr.stepBasis (BinPcsVerify.twBases d0.toNat n.toNat) step.toNat).map env.emb).getD u.toNat 0
  gf w := env.emb ⟨w.toNat, w.toNat_lt⟩
  corr t b n := env.corr ((List.range n.toNat).map fun k => t.s.getD (b.toNat + k) 0)
  weight t b n := env.wt ((List.range n.toNat).map fun k => t.s.getD (b.toNat + k) 0)

/-! ## Reading the scratch list -/

theorem u_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat]; omega

theorem u_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; omega

theorem u_sub_ofNat {n k : Nat} (hk : k ≤ n) (h : n < 2 ^ 64) : (UInt64.ofNat n - UInt64.ofNat k).toNat = n - k := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat h, u_ofNat (by omega)]; omega)),
    u_ofNat h, u_ofNat (by omega)]

theorem getD_mid (p l : List F) (k : Nat) : (p ++ l).getD (p.length + k) 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem top_eq (p : List F) (c : F) (i j : Nat) (ok : Bool) (h : p.length + 1 < 2 ^ 64) :
    top (H := Model env) (⟨p ++ [c], i, j, ok⟩ : Tok env) = c := by
  show (p ++ [c]).getD (UInt64.ofNat (p ++ [c]).length - 1).toNat 0 = c
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, List.length_append, List.length_singleton,
    u_sub_ofNat (by omega) h, Nat.add_sub_cancel, ← Nat.add_zero p.length, getD_mid]
  rfl

/-! ## `eqVec` -/

/-- The `n` entries of `s` from `b`. -/
def vec (s : List F) (b n : Nat) : List F := (List.range n).map fun k => s.getD (b + k) 0

/-- The factor of `poly::eq_eval` at `x`, `y`. -/
def eqF (x y : F) : F := 1 - x - y + x * y + x * y

theorem eqTerm_eq (t : Tok env) (xb yb k : UInt64) (hx : xb.toNat + k.toNat < 2 ^ 64)
    (hy : yb.toNat + k.toNat < 2 ^ 64) :
    eqTerm (H := Model env) t xb yb k = eqF (t.s.getD (xb.toNat + k.toNat) 0) (t.s.getD (yb.toNat + k.toNat) 0) := by
  show (1 : F) - t.s.getD (xb + k).toNat 0 - t.s.getD (yb + k).toNat 0 +
    t.s.getD (xb + k).toNat 0 * t.s.getD (yb + k).toNat 0 + t.s.getD (xb + k).toNat 0 * t.s.getD (yb + k).toNat 0 = _
  rw [u_add hx, u_add hy]
  rfl

/-- `eqFrom` from `k` is the right fold of the first `k` factors onto `acc`. -/
theorem eqFrom_eq (t : Tok env) (xb yb : UInt64) : ∀ (n : Nat) (acc : F), xb.toNat + n < 2 ^ 64 →
    yb.toNat + n < 2 ^ 64 →
    eqFrom (H := Model env) t xb yb (UInt64.ofNat n) acc =
      (List.range n).foldr (fun m a => eqF (t.s.getD (xb.toNat + m) 0) (t.s.getD (yb.toNat + m) 0) * a) acc := by
  intro n
  induction n with
  | zero => intro acc _ _; rw [eqFrom]; simp
  | succ n ih =>
    intro acc hx hy
    have hn : n + 1 < 2 ^ 64 := by have := xb.toNat_lt; omega
    rw [eqFrom, dite_eq_left_of_eq_true (eq_true <| UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat hn]; simp))]
    have e : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
      apply UInt64.toNat_inj.1
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, u_sub_ofNat (by omega) hn, u_ofNat (by omega)]; rfl
    rw [e, eqTerm_eq env t xb yb _ (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega)]; omega),
      u_ofNat (by omega), ih _ (by omega) (by omega), List.range_succ, List.foldr_append]
    rfl

theorem foldr_eqEval (s : List F) : ∀ (n b b' : Nat),
    (List.range n).foldr (fun m a => eqF (s.getD (b + m) 0) (s.getD (b' + m) 0) * a) 1 =
      Sumcheck.eqEval (vec s b n) (vec s b' n) := by
  intro n
  induction n with
  | zero => intro b b'; simp [vec, Sumcheck.eqEval]
  | succ n ih =>
    intro b b'
    have hv : ∀ c, vec s c (n + 1) = s.getD c 0 :: vec s (c + 1) n := by
      intro c
      simp only [vec, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, Function.comp_def]
      congr 1
      exact List.map_congr_left fun k _ => by rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [hv, hv, Sumcheck.eqEval, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, ← ih (b + 1) (b' + 1)]
    have e : (fun m a => eqF (s.getD (b + (m + 1)) 0) (s.getD (b' + (m + 1)) 0) * a) =
        (fun m a => eqF (s.getD (b + 1 + m) 0) (s.getD (b' + 1 + m) 0) * a) := by
      funext m a
      rw [show b + (m + 1) = b + 1 + m by omega, show b' + (m + 1) = b' + 1 + m by omega]
    simp only [Nat.add_zero]
    rw [e]
    rfl

/-- **`eqVec` is `poly::eq_eval`.** For every state and every two vectors of `n` entries of its
    scratch list whose positions fit in `UInt64`, `eqVec` is `Sumcheck.eqEval` of them. -/
theorem eqVec_eq (t : Tok env) (xb yb n : UInt64) (hx : xb.toNat + n.toNat < 2 ^ 64)
    (hy : yb.toNat + n.toNat < 2 ^ 64) :
    eqVec (H := Model env) t xb yb n = Sumcheck.eqEval (vec t.s xb.toNat n.toNat) (vec t.s yb.toNat n.toNat) := by
  unfold eqVec
  have e : eqFrom (H := Model env) t xb yb n one = eqFrom (H := Model env) t xb yb (UInt64.ofNat n.toNat) 1 := by
    rw [UInt64.ofNat_toNat]; rfl
  rw [e, eqFrom_eq env t xb yb n.toNat 1 hx hy, foldr_eqEval]

/-! ## Degree-three rounds -/

/-- `cubicNext` at the model is `poly::interpolate_at` of `[m0, claim - m0, m1, m2]`. -/
theorem cubicNext_eq (c m0 m1 m2 r : F) :
    cubicNext (H := Model env) c m0 m1 m2 r = Sumcheck.interpolateAt env.node env.inv [m0, c - m0, m1, m2] r := by
  simp only [Sumcheck.interpolateAt, Sumcheck.prodExcept, List.length_cons, List.length_nil]
  simp [List.range, List.range.loop, List.filter, List.foldl, List.getD]
  rfl

/-- The scratch entries `cubicRounds` appends after the claim `c`: per round the three values
    received from position `i`, the challenge drawn at `j` and the reduced claim. -/
def cubicTail : Nat → Nat → F → Nat → List F
  | _, _, _, 0 => []
  | i, j, c, m + 1 =>
    let v := Sumcheck.interpolateAt env.node env.inv [env.rs i, c - env.rs i, env.rs (i + 1), env.rs (i + 2)] (env.ch j)
    [env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j, v] ++ cubicTail (i + 3) (j + 1) v m

/-- The claim after `m` degree-three rounds from `c`. -/
def cubicClaim : Nat → Nat → F → Nat → F
  | _, _, c, 0 => c
  | i, j, c, m + 1 =>
    cubicClaim (i + 3) (j + 1)
      (Sumcheck.interpolateAt env.node env.inv [env.rs i, c - env.rs i, env.rs (i + 1), env.rs (i + 2)] (env.ch j)) m

/-- The messages `cubicRounds` receives from position `i`: `vars` lists of three. -/
def cubicMsgs (i vars : Nat) : List (List F) :=
  (List.range vars).map fun k => [env.rs (i + 3 * k), env.rs (i + 3 * k + 1), env.rs (i + 3 * k + 2)]

theorem cubicRound_eq (p : List F) (c : F) (i j : Nat) (ok : Bool) (h : p.length + 6 < 2 ^ 64) :
    cubicRound (H := Model env) (⟨p ++ [c], i, j, ok⟩ : Tok env) =
      ⟨p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j,
        Sumcheck.interpolateAt env.node env.inv [env.rs i, c - env.rs i, env.rs (i + 1), env.rs (i + 2)] (env.ch j)],
        i + 3, j + 1, ok⟩ := by
  unfold cubicRound
  rw [top_eq env p c i j ok (by omega)]
  simp only [Ops.recv, Ops.draw, Ops.len, Ops.get, Ops.push, List.append_assoc, List.cons_append,
    List.singleton_append, List.nil_append]
  have hl : (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j]).length = p.length + 5 := by simp
  have g : ∀ k, k ≤ 4 → (UInt64.ofNat (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j]).length -
      UInt64.ofNat k).toNat = p.length + (5 - k) := by
    intro k hk; rw [hl, u_sub_ofNat (by omega) (by omega)]; omega
  rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, show (3 : UInt64) = UInt64.ofNat 3 from rfl,
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (1 : UInt64) = UInt64.ofNat 1 from rfl,
    g 4 (by decide), g 3 (by decide), g 2 (by decide), g 1 (by decide), getD_mid, getD_mid, getD_mid, getD_mid,
    ← cubicNext_eq]
  simp [Nat.add_assoc]

theorem cubic_iter (m : Nat) : ∀ (p : List F) (c : F) (i j : Nat) (ok : Bool), p.length + 1 + 5 * m < 2 ^ 64 →
    iter (cubicRound (H := Model env)) m (⟨p ++ [c], i, j, ok⟩ : Tok env) =
      ⟨p ++ c :: cubicTail env i j c m, i + 3 * m, j + m, ok⟩ := by
  induction m with
  | zero => intro p c i j ok _; simp [cubicTail, iter]
  | succ m ih =>
    intro p c i j ok h
    rw [iter, cubicRound_eq env p c i j ok (by omega)]
    have e : p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j,
        Sumcheck.interpolateAt env.node env.inv [env.rs i, c - env.rs i, env.rs (i + 1), env.rs (i + 2)] (env.ch j)] =
        (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j]) ++
          [Sumcheck.interpolateAt env.node env.inv [env.rs i, c - env.rs i, env.rs (i + 1), env.rs (i + 2)] (env.ch j)] := by
      simp
    rw [e, ih _ _ _ _ _ (by simp; omega), show i + 3 + 3 * m = i + 3 * (m + 1) by omega,
      show j + 1 + m = j + (m + 1) by omega]
    simp [cubicTail]

/-- **`cubicRounds` appends its rounds.** For every state whose scratch list leaves room for
    the claim and five entries a round, `cubicRounds` pushes the claim and `cubicTail`: per round
    the three values received, the challenge drawn and the reduced claim. -/
theorem cubicRounds_eq (t : Tok env) (claim : F) (vars : UInt64) (h : t.s.length + 1 + 5 * vars.toNat < 2 ^ 64) :
    cubicRounds (H := Model env) t claim vars =
      ⟨t.s ++ claim :: cubicTail env t.i t.j claim vars.toNat, t.i + 3 * vars.toNat, t.j + vars.toNat, t.ok⟩ := by
  unfold cubicRounds
  rw [loop_iter]
  exact cubic_iter env vars.toNat t.s claim t.i t.j t.ok h

theorem cubic_last : ∀ (m i j : Nat) (p : List F) (c : F),
    (p ++ c :: cubicTail env i j c m).getLast? = some (cubicClaim env i j c m) := by
  intro m
  induction m with
  | zero => intro i j p c; simp [cubicTail, cubicClaim]
  | succ m ih =>
    intro i j p c
    simp only [cubicTail, cubicClaim]
    have := ih (i + 3) (j + 1) (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.ch j])
      (Sumcheck.interpolateAt env.node env.inv [env.rs i, c - env.rs i, env.rs (i + 1), env.rs (i + 2)] (env.ch j))
    simpa using this

theorem cubic_rounds : ∀ (m i j : Nat) (c : F),
    Sumcheck.rounds env.node env.inv 3 env.ch j c (cubicMsgs env i m) = some (cubicClaim env i j c m) := by
  intro m
  induction m with
  | zero => intro i j c; rfl
  | succ m ih =>
    intro i j c
    have hm : cubicMsgs env i (m + 1) = [env.rs i, env.rs (i + 1), env.rs (i + 2)] :: cubicMsgs env (i + 3) m := by
      simp only [cubicMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero,
        Function.comp_def]
      congr 1
      exact List.map_congr_left fun k _ => by
        simp only [show i + 3 * (k + 1) = i + 3 + 3 * k by omega]
    rw [hm, Sumcheck.rounds]
    simp only [Sumcheck.reduceRound, Sumcheck.decodeRoundEvals, List.length_cons, List.length_nil,
      List.headD_cons, List.tail_cons]
    simp [ih, cubicClaim]

/-- **`cubicRounds` is `verify_rounds` at degree three.** For every state with room, the claim
    `Sumcheck.verifyRounds` returns for the `vars` messages `cubicRounds` received, at the
    challenges it drew from the state's draw position on, is the last entry it pushed, and the
    point is those challenges. -/
theorem cubicRounds_verify (t : Tok env) (claim : F) (vars : UInt64)
    (h : t.s.length + 1 + 5 * vars.toNat < 2 ^ 64) :
    Sumcheck.verifyRounds env.node env.inv claim (cubicMsgs env t.i vars.toNat) vars.toNat 3 env.ch t.j =
      some ((List.range vars.toNat).map (fun k => env.ch (t.j + k)),
        top (H := Model env) (cubicRounds (H := Model env) t claim vars)) := by
  rw [cubicRounds_eq env t claim vars h]
  have hl := cubic_last env vars.toNat t.i t.j t.s claim
  obtain ⟨pre, x, hpx⟩ : ∃ pre x, t.s ++ claim :: cubicTail env t.i t.j claim vars.toNat = pre ++ [x] :=
    ⟨(t.s ++ claim :: cubicTail env t.i t.j claim vars.toNat).dropLast,
      (t.s ++ claim :: cubicTail env t.i t.j claim vars.toNat).getLast (by simp),
      (List.dropLast_concat_getLast _).symm⟩
  rw [hpx] at hl ⊢
  have hlen : pre.length + 1 < 2 ^ 64 := by
    have := congrArg List.length hpx
    have hc : ∀ (i j : Nat) (c : F) (m : Nat), (cubicTail env i j c m).length = 5 * m := by
      intro i j c m
      induction m generalizing i j c with
      | zero => rfl
      | succ m ih => simp [cubicTail, ih]; omega
    simp [hc] at this; omega
  rw [top_eq env pre x _ _ _ hlen]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
  simp only [Sumcheck.verifyRounds, cubicMsgs, List.length_map, List.length_range, ne_eq, not_true_eq_false,
    ite_false]
  rw [show (List.range vars.toNat).map (fun k => [env.rs (t.i + 3 * k), env.rs (t.i + 3 * k + 1),
    env.rs (t.i + 3 * k + 2)]) = cubicMsgs env t.i vars.toNat from rfl, cubic_rounds, ← Option.some.inj hl]
  rfl

/-! ## Degree-two rounds -/

/-- The scratch entries `quadRounds` appends after the claim `c`: per round `c0`, `c2` received
    from position `i`, the challenge drawn at `j` and the next claim. -/
def quadTail : Nat → Nat → F → Nat → List F
  | _, _, _, 0 => []
  | i, j, c, m + 1 =>
    let v := Dsig.Crypto.HiddenAlgebra.quadNext c (env.rs i) (env.rs (i + 1)) (env.ch j)
    [env.rs i, env.rs (i + 1), env.ch j, v] ++ quadTail (i + 2) (j + 1) v m

/-- The messages `quadRounds` receives from position `i`. -/
def quadMsgs (i vars : Nat) : List (F × F) :=
  (List.range vars).map fun k => (env.rs (i + 2 * k), env.rs (i + 2 * k + 1))

theorem quadRound_eq (p : List F) (c : F) (i j : Nat) (ok : Bool) (h : p.length + 5 < 2 ^ 64) :
    quadRound (H := Model env) (⟨p ++ [c], i, j, ok⟩ : Tok env) =
      ⟨p ++ [c, env.rs i, env.rs (i + 1), env.ch j,
        Dsig.Crypto.HiddenAlgebra.quadNext c (env.rs i) (env.rs (i + 1)) (env.ch j)], i + 2, j + 1, ok⟩ := by
  unfold quadRound
  rw [top_eq env p c i j ok (by omega)]
  simp only [Ops.recv, Ops.draw, Ops.len, Ops.get, Ops.push, List.append_assoc, List.cons_append,
    List.singleton_append, List.nil_append]
  have hl : (p ++ [c, env.rs i, env.rs (i + 1), env.ch j]).length = p.length + 4 := by simp
  have g : ∀ k, k ≤ 3 → (UInt64.ofNat (p ++ [c, env.rs i, env.rs (i + 1), env.ch j]).length -
      UInt64.ofNat k).toNat = p.length + (4 - k) := by
    intro k hk; rw [hl, u_sub_ofNat (by omega) (by omega)]; omega
  rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl,
    show (1 : UInt64) = UInt64.ofNat 1 from rfl, g 3 (by decide), g 2 (by decide), g 1 (by decide),
    getD_mid, getD_mid, getD_mid]
  simp [Nat.add_assoc, quadNext, Dsig.Crypto.HiddenAlgebra.quadNext]
  rfl

theorem quad_iter (m : Nat) : ∀ (p : List F) (c : F) (i j : Nat) (ok : Bool), p.length + 1 + 4 * m < 2 ^ 64 →
    iter (quadRound (H := Model env)) m (⟨p ++ [c], i, j, ok⟩ : Tok env) =
      ⟨p ++ c :: quadTail env i j c m, i + 2 * m, j + m, ok⟩ := by
  induction m with
  | zero => intro p c i j ok _; simp [quadTail, iter]
  | succ m ih =>
    intro p c i j ok h
    rw [iter, quadRound_eq env p c i j ok (by omega)]
    have e : p ++ [c, env.rs i, env.rs (i + 1), env.ch j,
        Dsig.Crypto.HiddenAlgebra.quadNext c (env.rs i) (env.rs (i + 1)) (env.ch j)] =
        (p ++ [c, env.rs i, env.rs (i + 1), env.ch j]) ++
          [Dsig.Crypto.HiddenAlgebra.quadNext c (env.rs i) (env.rs (i + 1)) (env.ch j)] := by
      simp
    rw [e, ih _ _ _ _ _ (by simp; omega), show i + 2 + 2 * m = i + 2 * (m + 1) by omega,
      show j + 1 + m = j + (m + 1) by omega]
    simp [quadTail]

/-- **`quadRounds` appends its rounds**: the claim, then per round `c0`, `c2`, the challenge and
    the next claim. -/
theorem quadRounds_eq (t : Tok env) (claim : F) (vars : UInt64) (h : t.s.length + 1 + 4 * vars.toNat < 2 ^ 64) :
    quadRounds (H := Model env) t claim vars =
      ⟨t.s ++ claim :: quadTail env t.i t.j claim vars.toNat, t.i + 2 * vars.toNat, t.j + vars.toNat, t.ok⟩ := by
  unfold quadRounds
  rw [loop_iter]
  exact quad_iter env vars.toNat t.s claim t.i t.j t.ok h

theorem quad_last : ∀ (m i j : Nat) (p : List F) (c : F),
    (p ++ c :: quadTail env i j c m).getLast? = some (Sumcheck.quadRounds env.ch j c (quadMsgs env i m)) := by
  intro m
  induction m with
  | zero => intro i j p c; simp [quadTail, quadMsgs, Sumcheck.quadRounds]
  | succ m ih =>
    intro i j p c
    have hm : quadMsgs env i (m + 1) = (env.rs i, env.rs (i + 1)) :: quadMsgs env (i + 2) m := by
      simp only [quadMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero,
        Function.comp_def]
      congr 1
      exact List.map_congr_left fun k _ => by
        simp only [show i + 2 * (k + 1) = i + 2 + 2 * k by omega]
    rw [hm, Sumcheck.quadRounds]
    simp only [quadTail]
    have := ih (i + 2) (j + 1) (p ++ [c, env.rs i, env.rs (i + 1), env.ch j])
      (Dsig.Crypto.HiddenAlgebra.quadNext c (env.rs i) (env.rs (i + 1)) (env.ch j))
    simpa using this

/-- **`quadRounds` is `verify_quad_inner`.** For every state with room, `Sumcheck.verifyQuad`
    of the `vars` messages `quadRounds` received, at the challenges it drew, returns those
    challenges and the last entry it pushed. -/
theorem quadRounds_verify (t : Tok env) (claim : F) (vars : UInt64)
    (h : t.s.length + 1 + 4 * vars.toNat < 2 ^ 64) :
    Sumcheck.verifyQuad claim (quadMsgs env t.i vars.toNat) vars.toNat env.ch t.j =
      some ((List.range vars.toNat).map (fun k => env.ch (t.j + k)),
        top (H := Model env) (quadRounds (H := Model env) t claim vars)) := by
  rw [quadRounds_eq env t claim vars h]
  have hl := quad_last env vars.toNat t.i t.j t.s claim
  obtain ⟨pre, x, hpx⟩ : ∃ pre x, t.s ++ claim :: quadTail env t.i t.j claim vars.toNat = pre ++ [x] :=
    ⟨(t.s ++ claim :: quadTail env t.i t.j claim vars.toNat).dropLast,
      (t.s ++ claim :: quadTail env t.i t.j claim vars.toNat).getLast (by simp),
      (List.dropLast_concat_getLast _).symm⟩
  rw [hpx] at hl ⊢
  have hlen : pre.length + 1 < 2 ^ 64 := by
    have := congrArg List.length hpx
    have hc : ∀ (i j : Nat) (c : F) (m : Nat), (quadTail env i j c m).length = 4 * m := by
      intro i j c m
      induction m generalizing i j c with
      | zero => rfl
      | succ m ih => simp [quadTail, ih]; omega
    simp [hc] at this; omega
  rw [top_eq env pre x _ _ _ hlen]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
  simp only [Sumcheck.verifyQuad, quadMsgs, List.length_map, List.length_range, ne_eq, not_true_eq_false,
    ite_false]
  rw [Option.some.inj hl]
  rfl

/-! ## FFT-GKR layer rounds -/

/-- `Radix4FftGkr.roundNext` of the message received from position `i` at the challenge drawn at
    `j`. -/
def quartV (i j : Nat) (c : F) : F :=
  Radix4FftGkr.roundNext c (env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3)) (env.ch j)

/-- The scratch entries `quartRounds` appends after the claim `c`. -/
def quartTail : Nat → Nat → F → Nat → List F
  | _, _, _, 0 => []
  | i, j, c, m + 1 =>
    [env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3), env.ch j, quartV env i j c] ++
      quartTail (i + 4) (j + 1) (quartV env i j c) m

/-- The messages `quartRounds` receives from position `i`. -/
def quartMsgs (i q : Nat) : List (F × F × F × F) :=
  (List.range q).map fun k => (env.rs (i + 4 * k), env.rs (i + 4 * k + 1), env.rs (i + 4 * k + 2), env.rs (i + 4 * k + 3))

theorem quartRound_eq (p : List F) (c : F) (i j : Nat) (ok : Bool) (h : p.length + 7 < 2 ^ 64) :
    quartRound (H := Model env) (⟨p ++ [c], i, j, ok⟩ : Tok env) =
      ⟨p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3), env.ch j, quartV env i j c],
        i + 4, j + 1, ok⟩ := by
  unfold quartRound
  rw [top_eq env p c i j ok (by omega)]
  simp only [Ops.recv, Ops.draw, Ops.len, Ops.get, Ops.push, List.append_assoc, List.cons_append, List.nil_append]
  have hl : (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3), env.ch j]).length = p.length + 6 := by
    simp
  have g : ∀ k, k ≤ 5 → (UInt64.ofNat (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3),
      env.ch j]).length - UInt64.ofNat k).toNat = p.length + (6 - k) := by
    intro k hk; rw [hl, u_sub_ofNat (by omega) (by omega)]; omega
  rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl, show (4 : UInt64) = UInt64.ofNat 4 from rfl,
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl,
    show (1 : UInt64) = UInt64.ofNat 1 from rfl, g 5 (by decide), g 4 (by decide), g 3 (by decide),
    g 2 (by decide), g 1 (by decide), getD_mid, getD_mid, getD_mid, getD_mid, getD_mid]
  simp [Nat.add_assoc, quartNext, quartV, Radix4FftGkr.roundNext]
  rfl

theorem quart_iter (m : Nat) : ∀ (p : List F) (c : F) (i j : Nat) (ok : Bool), p.length + 1 + 6 * m < 2 ^ 64 →
    iter (quartRound (H := Model env)) m (⟨p ++ [c], i, j, ok⟩ : Tok env) =
      ⟨p ++ c :: quartTail env i j c m, i + 4 * m, j + m, ok⟩ := by
  induction m with
  | zero => intro p c i j ok _; simp [quartTail, iter]
  | succ m ih =>
    intro p c i j ok h
    rw [iter, quartRound_eq env p c i j ok (by omega)]
    have e : p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3), env.ch j, quartV env i j c] =
        (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3), env.ch j]) ++ [quartV env i j c] := by
      simp
    rw [e, ih _ _ _ _ _ (by simp; omega), show i + 4 + 4 * m = i + 4 * (m + 1) by omega,
      show j + 1 + m = j + (m + 1) by omega]
    simp [quartTail]

/-- **`quartRounds` appends its rounds**: the claim, then per round the four values received,
    the challenge drawn and the next claim. -/
theorem quartRounds_eq (t : Tok env) (claim : F) (q : UInt64) (h : t.s.length + 1 + 6 * q.toNat < 2 ^ 64) :
    quartRounds (H := Model env) t claim q =
      ⟨t.s ++ claim :: quartTail env t.i t.j claim q.toNat, t.i + 4 * q.toNat, t.j + q.toNat, t.ok⟩ := by
  unfold quartRounds
  rw [loop_iter]
  exact quart_iter env q.toNat t.s claim t.i t.j t.ok h

theorem quart_last : ∀ (m i j : Nat) (p : List F) (c : F),
    (p ++ c :: quartTail env i j c m).getLast? =
      some (Radix4FftGkr.chain c (quartMsgs env i m) ((List.range m).map fun k => env.ch (j + k))) := by
  intro m
  induction m with
  | zero => intro i j p c; simp [quartTail, quartMsgs, Radix4FftGkr.chain]
  | succ m ih =>
    intro i j p c
    have hm : quartMsgs env i (m + 1) =
        (env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3)) :: quartMsgs env (i + 4) m := by
      simp only [quartMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero,
        Function.comp_def]
      congr 1
      exact List.map_congr_left fun k _ => by
        simp only [show i + 4 * (k + 1) = i + 4 + 4 * k by omega]
    have hr : (List.range (m + 1)).map (fun k => env.ch (j + k)) =
        env.ch j :: (List.range m).map fun k => env.ch (j + 1 + k) := by
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, Function.comp_def]
      congr 1
      exact List.map_congr_left fun k _ => by rw [show j + (k + 1) = j + 1 + k by omega]
    rw [hm, hr, Radix4FftGkr.chain]
    simp only [quartTail]
    have := ih (i + 4) (j + 1) (p ++ [c, env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3), env.ch j])
      (quartV env i j c)
    simpa [quartV] using this

/-- **`quartRounds` is a layer's rounds.** For every state with room, the last entry
    `quartRounds` pushes is `Radix4FftGkr.chain` of the claim through the `q` messages it
    received at the challenges it drew. -/
theorem quartRounds_chain (t : Tok env) (claim : F) (q : UInt64) (h : t.s.length + 1 + 6 * q.toNat < 2 ^ 64) :
    top (H := Model env) (quartRounds (H := Model env) t claim q) =
      Radix4FftGkr.chain claim (quartMsgs env t.i q.toNat) ((List.range q.toNat).map fun k => env.ch (t.j + k)) := by
  rw [quartRounds_eq env t claim q h]
  have hl := quart_last env q.toNat t.i t.j t.s claim
  obtain ⟨pre, x, hpx⟩ : ∃ pre x, t.s ++ claim :: quartTail env t.i t.j claim q.toNat = pre ++ [x] :=
    ⟨(t.s ++ claim :: quartTail env t.i t.j claim q.toNat).dropLast,
      (t.s ++ claim :: quartTail env t.i t.j claim q.toNat).getLast (by simp),
      (List.dropLast_concat_getLast _).symm⟩
  rw [hpx] at hl ⊢
  have hlen : pre.length + 1 < 2 ^ 64 := by
    have := congrArg List.length hpx
    have hc : ∀ (i j : Nat) (c : F) (m : Nat), (quartTail env i j c m).length = 6 * m := by
      intro i j c m
      induction m generalizing i j c with
      | zero => rfl
      | succ m ih => simp [quartTail, ih]; omega
    simp [hc] at this; omega
  rw [top_eq env pre x _ _ _ hlen]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
  exact Option.some.inj hl

/-! ## An FFT-GKR layer's final check -/

omit [DecidableEq F] in
theorem interp_fold (B : Nat → F) : ∀ (xs : List F) (j : Nat) (acc : F),
    Radix4FftGkr.interp B j xs acc = (List.range xs.length).foldl (fun a u => a + xs.getD u 0 * B (j + u)) acc := by
  intro xs
  induction xs with
  | nil => intro j acc; rfl
  | cons x xs ih =>
    intro j acc
    rw [Radix4FftGkr.interp, ih, List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    congr 1
    funext a u
    rw [show j + 1 + u = j + (u + 1) by omega]

theorem foldl_mem_congr {α β : Type} (f g : α → β → α) : ∀ (l : List β) (a : α),
    (∀ a u, u ∈ l → f a u = g a u) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h a x (List.mem_cons_self ..)]
    exact foldl_mem_congr f g l _ fun a u hu => h a u (List.mem_cons_of_mem _ hu)

/-- Entry `u` of step `step`'s basis in `Subspaces::coset(d0, n)`, embedded; zero past it. -/
def basisAt (d0 n step u : Nat) : F :=
  ((Radix4FftGkr.stepBasis (BinPcsVerify.twBases d0 n) step).map env.emb).getD u 0

/-- **`interpK` is `verify_in`'s fold.** For every state and every `q` entries from `rb` whose
    positions fit in `UInt64`, `interpK` is `Radix4FftGkr.interp` of them against the step's
    basis from entry `off`. -/
theorem interpK_eq (t : Tok env) (rb q d0 n step off : UInt64) (acc : F) (hr : rb.toNat + q.toNat < 2 ^ 64)
    (ho : q.toNat + off.toNat < 2 ^ 64) :
    interpK (H := Model env) t rb q d0 n step off acc =
      Radix4FftGkr.interp (fun u => basisAt env d0.toNat n.toNat step.toNat (u + off.toNat)) 0
        (vec t.s rb.toNat q.toNat) acc := by
  unfold interpK
  rw [loop_eq, interp_fold]
  simp only [vec, List.length_map, List.length_range, Nat.zero_add]
  refine foldl_mem_congr _ _ _ _ fun a u hu => ?_
  have hu' := List.mem_range.1 hu
  have h1 : (rb + UInt64.ofNat u).toNat = rb.toNat + u := by
    rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]
  have h2 : (UInt64.ofNat u + off).toNat = u + off.toNat := by
    rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]
  simp only [Ops.get, Ops.basis, Ops.add, Ops.mul, h1, h2]
  simp [List.getD_eq_getElem?_getD, hu', basisAt]

/-- **The final check of an FFT-GKR layer.** For every state, every `q` entries `r_j` from `rjb`
    and `rho` from `rhob` whose positions fit in `UInt64`, `layerRhsK` is `Radix4FftGkr.layerRhs`
    at `Subspaces::coset(d0, n)`, steps `step0` and `step0 + 1`. -/
theorem layerRhsK_eq (t : Tok env) (rjb rhob q d0 n step0 : UInt64) (rU0 rU1 v00 v01 v10 v11 : F)
    (hj : rjb.toNat + q.toNat < 2 ^ 64) (hr : rhob.toNat + q.toNat < 2 ^ 64) (hq : q.toNat + 1 < 2 ^ 64)
    (hs : step0.toNat + 1 < 2 ^ 64) :
    layerRhsK (H := Model env) t rjb rhob q d0 n step0 rU0 rU1 v00 v01 v10 v11 =
      Radix4FftGkr.layerRhs env.emb (BinPcsVerify.twBases d0.toNat n.toNat) step0.toNat rU0 rU1
        (vec t.s rjb.toNat q.toNat) (vec t.s rhob.toNat q.toNat) (v00, v01, v10, v11) := by
  have hs' : (step0 + 1).toNat = step0.toNat + 1 := u_add (by simpa using hs)
  unfold layerRhsK
  rw [interpK_eq env t rhob q d0 n step0 1 _ hr (by simpa using hq),
    interpK_eq env t rhob q d0 n (step0 + 1) 0 _ hr (by simp; omega),
    eqVec_eq env t rjb rhob q hj hr]
  simp only [Radix4FftGkr.layerRhs, Ops.tw, Ops.basis, Ops.add, Ops.mul, Ops.one, UnifiedC.one, hs', basisAt]
  rfl

#assert_std_axioms loop_iter top_eq eqFrom_eq foldr_eqEval eqVec_eq cubicNext_eq cubicRound_eq cubicRounds_eq
  cubic_last cubic_rounds cubicRounds_verify quadRound_eq quadRounds_eq quad_last quadRounds_verify quartRound_eq
  quartRounds_eq quart_last quartRounds_chain interp_fold interpK_eq layerRhsK_eq

end Dsig.Verifier.UnifiedCSound
