-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenRun
import Dsig.Piop.TwistNodes

/-!
# `Dsig.Crypto.HiddenRounds` — sum-check rounds in a verifier program, and how to bound a program

`hidden::verify_rounds` is written over `Algebra`: `degree` values are received, a challenge is
drawn, and `reduce_round` takes the next claim to be a public combination of the running claim and
the received values (`lagrange_at`). So a sum-check costs the hiding mode no product.

* `recvs`, `coins`, `rounds`: receive several values, draw several coins, run a sum-check; each as a
  `VProg`. `nodeForm` is `Recorder::reduce_round` on forms; `nodeForm_val`: its value is
  `Dsig.Piop.Twist.nodeNext`, the transparent reduction, in characteristic 2.
* `Val env f c`: the form `f` has the value `c` on the wires `env`, whatever wires follow.
* `clear_rounds`: the transparent run of `rounds` is `scRunNodes` against the strategy that reads
  the program's messages.
* `Bound Q msg S p i dr env n X`: from the state `(i, dr, env)` the transparent run of `p` accepts at
  most `X / |S|` of its `n` coins. The rules (`Bound.recvs`, `Bound.coins`, `Bound.rounds`, …) bound
  a program from its parts; `Bound.rounds` is `sumcheck_sound_terms_nodes` with a continuation.
-/

namespace Dsig.Crypto.HiddenRun

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

section Forms

variable {R : Type} [LawfulCommRing R]

/-- On the wires `env`, and on every longer list of wires, `f` has the value `c`. -/
def Val (env : List R) (f : Lin R) (c : R) : Prop := ∀ ext, f.eval (wire zero (env ++ ext)) = c

theorem Val.here {env : List R} {f : Lin R} {c : R} (h : Val env f c) : f.eval (wire zero env) = c := by
  have := h []; rwa [List.append_nil] at this

theorem Val.ext {env : List R} {f : Lin R} {c : R} (h : Val env f c) (e : List R) : Val (env ++ e) f c := by
  intro ext; rw [List.append_assoc]; exact h _

theorem Val.const (env : List R) (a : R) : Val env (Lin.const a) a := fun _ => Lin.eval_const _ _

theorem Val.at {env : List R} {i : Nat} (hi : i < env.length) : Val env (Lin.at' i) (env.getD i zero) := by
  intro ext
  rw [Lin.eval_at]
  unfold wire
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem Val.plus {env : List R} {f g : Lin R} {a b : R} (hf : Val env f a) (hg : Val env g b) :
    Val env (f.plus g) (add a b) := fun ext => by rw [Lin.eval_plus, hf ext, hg ext]

theorem Val.smul {env : List R} {f : Lin R} {a : R} (k : R) (hf : Val env f a) :
    Val env (f.smul k) (mul k a) := fun ext => by rw [Lin.eval_smul, hf ext]

/-- `Σ_{i < n} f i`. -/
def Lin.sum (f : Nat → Lin R) : Nat → Lin R
  | 0 => Lin.const zero
  | n + 1 => (Lin.sum f n).plus (f n)

theorem Val.sum {env : List R} {f : Nat → Lin R} {a : Nat → R} : ∀ n, (∀ i, i < n → Val env (f i) (a i)) →
    Val env (Lin.sum f n) (sumTo a n)
  | 0, _ => Val.const env zero
  | n + 1, h => (Val.sum n fun i hi => h i (Nat.lt_succ_of_lt hi)).plus (h n (Nat.lt_succ_self n))

/-- Wire `env.length + j` of `env` followed by a block of `s` wires. -/
theorem Val.block (env : List R) (s : Nat) (f : Nat → R) {j : Nat} (hj : j < s) :
    Val (env ++ (List.range s).map f) (Lin.at' (env.length + j)) (f j) := by
  have h := Val.at (env := env ++ (List.range s).map f) (i := env.length + j) (by simp; omega)
  rwa [show (env ++ (List.range s).map f).getD (env.length + j) zero = f j by
    simp [List.getD_eq_getElem?_getD, hj]] at h

end Forms

/-! ## 1. Blocks of messages, coins and rounds -/

section Blocks

variable {R P : Type}

/-- Receive `s` values. -/
def recvs : Nat → VProg R P → VProg R P
  | 0, k => k
  | s + 1, k => .recv (recvs s k)

/-- Draw `a` coins. -/
def coins : Nat → (List R → VProg R P) → VProg R P
  | 0, k => k []
  | a + 1, k => .coin fun r => coins a fun z => k (r :: z)

variable [LawfulField R]

/-- `lagrange_at`: the weight of node `i` among the nodes `0 … n - 1` at `r`. -/
def lagr (node : Nat → R) (n i : Nat) (r : R) : R :=
  mul (prodSkip (fun j => sub r (node j)) i n)
    (LawfulField.inv (prodSkip (fun j => sub (node i) (node j)) i n))

/-- **`reduce_round`** on forms: the values at the nodes are the wires from `n` on, the value at node
`1` is `claim + msg₀`. -/
def nodeForm (node : Nat → R) (deg : Nat) (claim : Lin R) (n : Nat) (r : R) : Lin R :=
  Lin.sum (fun i => (if i = 0 then Lin.at' n else if i = 1 then claim.plus (Lin.at' n)
    else Lin.at' (n + (i - 1))).smul (lagr node (deg + 1) i r)) (deg + 1)

/-- **`verify_rounds`**: `v` rounds of `deg` values from the running claim; the continuation gets the
number of wires, the point and the reduced claim. -/
def rounds (node : Nat → R) (deg : Nat) : Nat → Nat → Lin R → List R →
    (Nat → List R → Lin R → VProg R P) → VProg R P
  | 0, n, c, pt, k => k n pt c
  | v + 1, n, c, pt, k =>
    recvs deg (.coin fun r => rounds node deg v (n + deg) (nodeForm node deg c n r) (pt ++ [r]) k)

theorem nodeForm_val (h2 : Char2 R) (node : Nat → R) (deg : Nat) (hd : 0 < deg) (claim : Lin R)
    (env : List R) (c : R) (hc : Val env claim c) (f : Nat → R) (r : R) :
    Val (env ++ (List.range deg).map f) (nodeForm node deg claim env.length r)
      (nodeNext node c ((List.range deg).map f) r) := by
  have hlen : ((List.range deg).map f).length = deg := by simp
  unfold nodeNext interpAt
  rw [hlen]
  have h0 : ((List.range deg).map f).getD 0 zero = f 0 := by simp [List.getD_eq_getElem?_getD, hd]
  refine Val.sum (deg + 1) (fun i hi => ?_)
  show Val _ (Lin.smul (lagr node (deg + 1) i r) _) (mul (decodeRound c ((List.range deg).map f) i)
    (lagr node (deg + 1) i r))
  rw [mul_comm]
  apply Val.smul
  unfold decodeRound
  by_cases hi0 : i = 0
  · rw [ite_eq_left hi0, ite_eq_left hi0, h0]
    exact Val.block env deg f hd
  · rw [ite_eq_right hi0, ite_eq_right hi0]
    by_cases hi1 : i = 1
    · rw [ite_eq_left hi1, ite_eq_left hi1, h0]
      have hs : sub c (f 0) = add c (f 0) := by
        have : add (f 0) (f 0) = zero := by
          rw [show add (f 0) (f 0) = mul (add one one) (f 0) by field_alg, show add one one = (zero : R) from h2,
            LawfulCommRing.zero_mul]
        rw [sub_eq_add_neg]
        congr 1
        exact add_left_cancel (a := f 0) (by rw [add_right_neg, this])
      rw [hs]
      exact (hc.ext _).plus (Val.block env deg f hd)
    · rw [ite_eq_right hi1, ite_eq_right hi1]
      have : ((List.range deg).map f).getD (i - 1) zero = f (i - 1) := by
        simp [List.getD_eq_getElem?_getD, show i - 1 < deg by omega]
      rw [this]
      exact Val.block env deg f (by omega)

end Blocks

/-! ## 2. Their transparent runs -/

section Runs

variable {R P : Type} [LawfulField R] [DecidableEq R] (Q : P → R → Bool) (msg : Nat → List R → R)

omit [LawfulField R] [DecidableEq R] in
theorem range_msgs (f : Nat → R) (s : Nat) :
    (List.range (s + 1)).map f = f 0 :: (List.range s).map (fun j => f (j + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

theorem clear_recvs : ∀ (s : Nat) (k : VProg R P) (i : Nat) (dr env us : List R),
    clear Q msg (recvs s k) i dr env us
      = clear Q msg k (i + s) dr (env ++ (List.range s).map fun j => msg (i + j) dr) us
  | 0, k, i, dr, env, us => by simp [recvs]
  | s + 1, k, i, dr, env, us => by
    show clear Q msg (recvs s k) (i + 1) dr (env ++ [msg i dr]) us = _
    rw [clear_recvs s k (i + 1), range_msgs, List.append_assoc]
    simp only [Nat.add_zero, List.singleton_append, show ∀ j, i + 1 + j = i + (j + 1) by omega]

theorem clear_coins : ∀ (z : List R) (k : List R → VProg R P) (i : Nat) (dr env rest : List R),
    clear Q msg (coins z.length k) i dr env (z ++ rest) = clear Q msg (k z) i (dr ++ z) env rest
  | [], k, i, dr, env, rest => by simp [coins]
  | r :: z, k, i, dr, env, rest => by
    show clear Q msg (coins z.length fun z => k (r :: z)) i (dr ++ [r]) env (z ++ rest) = _
    rw [clear_coins z, List.append_assoc, List.singleton_append]

/-- The strategy of a sum-check whose first message has number `i₀` and is sent after the coins `d₀`. -/
def roundStrat (deg i₀ : Nat) (d₀ : List R) (pref : List R) : List R :=
  (List.range deg).map fun j => msg (i₀ + deg * pref.length + j) (d₀ ++ pref)

/-- **The run of a sum-check** ends, at the challenges `ρ`, in the state of its continuation, with a
form whose value is the claim `scRunNodes` reaches. -/
theorem clear_rounds (h2 : Char2 R) (node : Nat → R) (deg : Nat) (hd : 0 < deg)
    (k : Nat → List R → Lin R → VProg R P) (i₀ : Nat) (d₀ : List R) :
    ∀ (ρ pref : List R) (env : List R) (f : Lin R) (c : R) (pt : List R), Val env f c →
      ∃ ext f' c', ext.length = deg * ρ.length ∧ Val (env ++ ext) f' c' ∧
        scRunNodes node (roundStrat msg deg i₀ d₀) (fun _ => deg) pref c ρ = some c' ∧
        ∀ rest, clear Q msg (rounds node deg ρ.length env.length f pt k) (i₀ + deg * pref.length) (d₀ ++ pref)
            env (ρ ++ rest)
          = clear Q msg (k (env ++ ext).length (pt ++ ρ) f') (i₀ + deg * (pref.length + ρ.length))
              (d₀ ++ (pref ++ ρ)) (env ++ ext) rest
  | [], pref, env, f, c, pt, hv => ⟨[], f, c, by simp, by rwa [List.append_nil], rfl, fun rest => by
      simp [rounds]⟩
  | r :: ρ, pref, env, f, c, pt, hv => by
    let ms : List R := (List.range deg).map fun j => msg (i₀ + deg * pref.length + j) (d₀ ++ pref)
    have hms : ms.length = deg := by simp [ms]
    have hv' := nodeForm_val h2 node deg hd f env c hv (fun j => msg (i₀ + deg * pref.length + j) (d₀ ++ pref)) r
    have hlen : (env ++ ms).length = env.length + deg := by rw [List.length_append, hms]
    obtain ⟨ext, f', c', h1, h3, h4, h5⟩ := clear_rounds h2 node deg hd k i₀ d₀ ρ (pref ++ [r]) (env ++ ms)
      (nodeForm node deg f env.length r) (nodeNext node c ms r) (pt ++ [r]) hv'
    refine ⟨ms ++ ext, f', c', ?_, by rwa [← List.append_assoc], ?_, fun rest => ?_⟩
    · rw [List.length_append, h1, hms, List.length_cons, Nat.mul_succ, Nat.add_comm]
    · simp only [scRunNodes]
      have hl : (roundStrat msg deg i₀ d₀ pref).length = deg := hms
      rw [ite_eq_left (by rw [hl]; exact ⟨rfl, hd⟩)]
      exact h4
    · have h6 := h5 rest
      rw [hlen] at h6
      show clear Q msg (recvs deg (.coin fun r => rounds node deg ρ.length (env.length + deg)
        (nodeForm node deg f env.length r) (pt ++ [r]) k)) _ _ env (r :: (ρ ++ rest)) = _
      rw [clear_recvs]
      show clear Q msg (rounds node deg ρ.length (env.length + deg) (nodeForm node deg f env.length r) (pt ++ [r]) k)
        (i₀ + deg * pref.length + deg) (d₀ ++ pref ++ [r]) (env ++ ms) (ρ ++ rest) = _
      rw [show i₀ + deg * pref.length + deg = i₀ + deg * (pref ++ [r]).length by
        rw [List.length_append, List.length_singleton, Nat.mul_succ, Nat.add_assoc], List.append_assoc d₀, h6]
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons, List.length_nil]
      rw [show pref.length + (0 + 1) + ρ.length = pref.length + (ρ.length + 1) by omega]

end Runs

/-! ## 3. Bounds -/

section Bounds

variable {R P : Type} [LawfulField R] [DecidableEq R] {Q : P → R → Bool} {msg : Nat → List R → R} {S : List R}

/-- From the state `(i, dr, env)` the transparent run of `p` accepts at most `X · |S|^(n-1)` of the
`|S|^n` tuples of its next `n` coins. -/
def Bound (Q : P → R → Bool) (msg : Nat → List R → R) (S : List R) (p : VProg R P) (i : Nat)
    (dr env : List R) (n X : Nat) : Prop :=
  ((tuples S n).filter fun us => clear Q msg p i dr env us).length * S.length ≤ X * S.length ^ n

namespace Bound

theorem mono {p : VProg R P} {i : Nat} {dr env : List R} {n X Y : Nat} (h : Bound Q msg S p i dr env n X)
    (hXY : X ≤ Y) : Bound Q msg S p i dr env n Y := Nat.le_trans h (Nat.mul_le_mul_right _ hXY)

/-- A run that is refused at every coin. -/
theorem refused {p : VProg R P} {i : Nat} {dr env : List R} {n X : Nat}
    (h : ∀ us, clear Q msg p i dr env us = false) : Bound Q msg S p i dr env n X := by
  unfold Bound
  rw [List.filter_eq_nil_iff.mpr (fun us _ => by rw [h us]; decide)]
  simp

/-- A run that is accepted only where another is. -/
theorem of_imp {p q : VProg R P} {i i' : Nat} {dr dr' env env' : List R} {n X : Nat}
    (h : Bound Q msg S q i' dr' env' n X)
    (himp : ∀ us, clear Q msg p i dr env us = true → clear Q msg q i' dr' env' us = true) :
    Bound Q msg S p i dr env n X :=
  Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun us _ => himp us)) h

theorem recvs {k : VProg R P} {s i : Nat} {dr env : List R} {n X : Nat}
    (h : Bound Q msg S k (i + s) dr (env ++ (List.range s).map fun j => msg (i + j) dr) n X) :
    Bound Q msg S (HiddenRun.recvs s k) i dr env n X :=
  h.of_imp fun us hus => by rwa [clear_recvs] at hus

theorem mul {a b : Lin R} {k : VProg R P} {i : Nat} {dr env : List R} {n X : Nat}
    (h : Bound Q msg S k i dr
      (env ++ [CommRingOps.mul (a.eval (wire zero env)) (b.eval (wire zero env))]) n X) :
    Bound Q msg S (.mul a b k) i dr env n X := h

theorem check {x : Lin R} {k : VProg R P} {i : Nat} {dr env : List R} {n X : Nat}
    (h : x.eval (wire zero env) = zero → Bound Q msg S k i dr env n X) :
    Bound Q msg S (.check x k) i dr env n X := by
  by_cases hx : x.eval (wire zero env) = zero
  · exact (h hx).of_imp fun us hus => by
      simp only [clear, Bool.and_eq_true] at hus; exact hus.2
  · exact refused fun us => by simp only [clear, decide_eq_false hx, Bool.false_and]

theorem claim {p : P} {x : Lin R} {k : VProg R P} {i : Nat} {dr env : List R} {n X : Nat}
    (h : Q p (x.eval (wire zero env)) = true → Bound Q msg S k i dr env n X) :
    Bound Q msg S (.claim p x k) i dr env n X := by
  by_cases hx : Q p (x.eval (wire zero env)) = true
  · exact (h hx).of_imp fun us hus => by
      simp only [clear, Bool.and_eq_true] at hus; exact hus.2
  · exact refused fun us => by simp only [clear, Bool.eq_false_iff.mpr hx, Bool.false_and]

/-- `a` coins of which at most `X / |S|` are good for the prover, then a program bounded from the
others. -/
theorem coins {k : List R → VProg R P} {a i : Nat} {dr env : List R} {n X Y : Nat} (A : List R → Bool)
    (hA : ((tuples S a).filter A).length * S.length ≤ X * S.length ^ a)
    (h : ∀ z, z ∈ tuples S a → A z = false → Bound Q msg S (k z) i (dr ++ z) env n Y) :
    Bound Q msg S (HiddenRun.coins a k) i dr env (a + n) (X + Y) :=
  count_compose S a n X Y A _ hA fun z hz hAz => by
    have hl := tuples_length S a z hz
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun us _ hus => ?_)) (h z hz hAz)
    rwa [← hl, clear_coins] at hus

/-- Coins that decide nothing yet. -/
theorem coins_any {k : List R → VProg R P} {a i : Nat} {dr env : List R} {n Y : Nat}
    (h : ∀ z, z ∈ tuples S a → Bound Q msg S (k z) i (dr ++ z) env n Y) :
    Bound Q msg S (HiddenRun.coins a k) i dr env (a + n) Y := by
  have := coins (X := 0) (fun _ => false)
    (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp) (fun z hz _ => h z hz)
  rwa [Nat.zero_add] at this

/-- **A sum-check on a false claim.** If the running claim is not the cube sum of `ts`, the prover
gains at most `deg · v / |S|` before the continuation starts from a reduced claim that is not the
value of `ts` at the point. -/
theorem rounds (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    {deg v : Nat} (hd : 0 < deg) (hnd : NodesDistinct node (deg + 1))
    {k : Nat → List R → Lin R → VProg R P} {i : Nat} {dr env : List R} {f : Lin R} {c : R} (hv : Val env f c)
    (ts : List (Term R)) (hval : TermsValid ts) (hdeg : ∀ t ∈ ts, ∀ i, termDeg t i ≤ deg)
    (hfalse : c ≠ cubeSum ts v) {n X : Nat}
    (h : ∀ ρ ∈ tuples S v, ∀ ext f' c', ext.length = deg * v → Val (env ++ ext) f' c' → c' ≠ evalMle ts ρ →
      Bound Q msg S (k (env ++ ext).length ρ f') (i + deg * v) (dr ++ ρ) (env ++ ext) n X) :
    Bound Q msg S (HiddenRun.rounds node deg v env.length f [] k) i dr env (v + n) (v * deg + X) := by
  have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 v ts hval (fun _ => deg) (fun _ => hnd) hdeg
    (roundStrat msg deg i dr) c hfalse
  rw [degSum_const _ deg v 0 (fun _ _ => rfl)] at hsc
  refine count_compose S v n _ X _ _ hsc fun ρ hρ hAρ => ?_
  have hl := tuples_length S v ρ hρ
  obtain ⟨ext, f', c', h3, h4, h5, h6⟩ := clear_rounds Q msg h2 node deg hd k i dr ρ [] env f c [] hv
  rw [h5] at hAρ
  have hne : c' ≠ evalMle ts ρ := fun he => by rw [he, decide_eq_true rfl] at hAρ; exact absurd hAρ (by decide)
  rw [hl] at h3
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun us _ hus => ?_)) (h ρ hρ ext f' c' h3 h4 hne)
  have h7 := h6 us
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil, List.nil_append, Nat.zero_add, hl] at h7
  rwa [h7] at hus

/-- A sum-check whose claim is not known to be false. -/
theorem rounds_any (h2 : Char2 R) (node : Nat → R) {deg v : Nat} (hd : 0 < deg)
    {k : Nat → List R → Lin R → VProg R P} {i : Nat} {dr env : List R} {f : Lin R} {c : R} (hv : Val env f c)
    {n X : Nat}
    (h : ∀ ρ ∈ tuples S v, ∀ ext f' c', ext.length = deg * v → Val (env ++ ext) f' c' →
      Bound Q msg S (k (env ++ ext).length ρ f') (i + deg * v) (dr ++ ρ) (env ++ ext) n X) :
    Bound Q msg S (HiddenRun.rounds node deg v env.length f [] k) i dr env (v + n) X := by
  have := count_compose S v n 0 X (fun _ => false)
    (fun us => clear Q msg (HiddenRun.rounds node deg v env.length f [] k) i dr env us)
    (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp) (fun ρ hρ _ => ?_)
  · rwa [Nat.zero_add] at this
  have hl := tuples_length S v ρ hρ
  obtain ⟨ext, f', c', h3, h4, _, h6⟩ := clear_rounds Q msg h2 node deg hd k i dr ρ [] env f c [] hv
  rw [hl] at h3
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun us _ hus => ?_)) (h ρ hρ ext f' c' h3 h4)
  have h7 := h6 us
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil, List.nil_append, Nat.zero_add, hl] at h7
  rwa [h7] at hus

end Bound

end Bounds

#assert_std_axioms nodeForm_val clear_recvs clear_coins clear_rounds Bound.coins Bound.rounds Bound.rounds_any

end Dsig.Crypto.HiddenRun
