-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dsig.Tactics.StdAxioms
import Dsig.Spine.BinPcsVerify
import Dsig.Piop.PointerLinkMirror

/-!
# Six interval folds of the GF320 terminal functional

This is the line check of the row phi experiment (docs/notes/phi-reduction.md). The verifier
uses the concrete binary extension of Dsig. A term is an arithmetic expression
whose fixed inputs advance through one common Frobenius orbit. The free
coordinates move along the same line at every occurrence. This separation
makes the degree independent of the length of the orbit.

The initial dual-basis and row/column identities, agreement of the runtime
with this model, and sampling the challenges are separate obligations.
The single-step bound counts exceptional challenges for a fixed prefix.
The six-fold bound counts full tapes even when later messages depend on
all earlier coins. For N distinct uniform independent choices per draw the
conditional interactive error is at most 126/N.
It makes no Fiat-Shamir or quantum random oracle claim.
-/
namespace Dreggference.Evm.PhiInterval

set_option autoImplicit false
open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing Dsig.Piop.PointerLink
open Dsig.Spine.BinPcsVerify (E add_self)
open Dsig.Crypto.RingSwitchSubfield (rsum)

abbrev Point := Fin 24 → E

def twist (m : Nat) (a : Point) : Point := fun i => sqIter (a i) m

def line (a b : Point) (t : E) : Point :=
  fun i => add (a i) (mul t (add (a i) (b i)))

private theorem cancel (x y : E) : add x (add x y) = y := by
  rw [← add_assoc, add_self, zero_add]

theorem line_zero (a b : Point) : line a b zero = a := by
  funext i; simp only [line, zero_mul, add_zero]

theorem line_one (a b : Point) : line a b one = b := by
  funext i; simp only [line, one_mul, cancel]

theorem twist_add (n : Nat) (x y : E) :
    sqIter (add x y) n = add (sqIter x n) (sqIter y n) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h : mul (add x y) (add x y) = add (mul x x) (mul y y) := by
      rw [left_distrib, right_distrib, right_distrib, mul_comm y x,
        add_assoc, ← add_assoc (mul x y), add_self, zero_add]
    simp only [sqIter, h, ih]

theorem twist_mul (n : Nat) (x y : E) :
    sqIter (mul x y) n = mul (sqIter x n) (sqIter y n) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h : mul (mul x y) (mul x y) = mul (mul x x) (mul y y) := by
      rw [mul_assoc, ← mul_assoc y x y, mul_comm y x, mul_assoc x y y, ← mul_assoc]
    simp only [sqIter, h, ih]

theorem twist_zero (n : Nat) : sqIter (zero : E) n = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sqIter, zero_mul, ih]

theorem twist_injective (n : Nat) : Function.Injective (fun x : E => sqIter x n) := by
  intro x y h
  have e : sqIter (add x y) n = zero := by
    change sqIter x n = sqIter y n at h
    rw [twist_add, h, add_self]
  have aux (a : E) (k : Nat) : sqIter a k = zero → a = zero := by
    induction k generalizing a with
    | zero => exact id
    | succ k ih =>
      intro eq
      exact (LawfulIntegralDomain.mul_eq_zero a a (ih _ eq)).elim id id
  exact add_right_cancel (c := y) ((aux _ _ e).trans (add_self y).symm)

/-- Fixed coefficients are at orbit position zero. Only the variables
    move in a line restriction. -/
inductive Expr where
  | fixed (x : E)
  | coord (i : Fin 24)
  | plus (p q : Expr)
  | times (p q : Expr)

def Expr.eval (j : Nat) (a : Point) : Expr → E
  | .fixed x => sqIter x j
  | .coord i => a i
  | .plus p q => add (p.eval j a) (q.eval j a)
  | .times p q => mul (p.eval j a) (q.eval j a)

def Expr.degree : Expr → Nat
  | .fixed _ => 0
  | .coord _ => 1
  | .plus p q => max p.degree q.degree
  | .times p q => p.degree + q.degree

theorem Expr.covariant (p : Expr) (a : Point) (j m : Nat) :
    sqIter (p.eval j a) m = p.eval (j+m) (twist m a) := by
  induction p with
  | fixed x => exact BinExt320.sqIter_add x j m
  | coord i => rfl
  | plus p q hp hq => simp only [eval, twist_add, hp, hq]
  | times p q hp hq => simp only [eval, twist_mul, hp, hq]

theorem Expr.line_degree (p : Expr) (a b : Point) (j : Nat) :
    PolyDeg (fun t => p.eval j (line a b t)) p.degree := by
  induction p with
  | fixed x => exact polyDeg_const _ _
  | coord i =>
    exact polyDeg_add (polyDeg_const (a i) 1)
      (polyDeg_mul polyDeg_id (polyDeg_const (add (a i) (b i)) 0))
  | plus p q hp hq =>
    exact polyDeg_add (polyDeg_mono (Nat.le_max_left _ _) hp)
      (polyDeg_mono (Nat.le_max_right _ _) hq)
  | times p q hp hq => exact polyDeg_mul hp hq

section Sparse
open Expr
local infixl:65 " ⊕ₑ " => Expr.plus
local infixl:70 " ⊗ₑ " => Expr.times

private def factors (n : Nat) (f : Nat → Expr) : Expr :=
  (List.range n).foldr (fun i p => f i ⊗ₑ p) (.fixed one)

/-- Sparse terminal of the row phi experiment. In wire order
    a = [r₀..r₄, x₀..x₈, six X parameters, four Y parameters].
    z is the native 14-variable input. c is the 15-scalar constant
    vector before twisting, in the experiment's order: six powers,
    four corrections, and five dual Y coefficients. -/
def sparse (z c : Nat → E) : Expr :=
  let a := fun i => coord (Fin.ofNat 24 i)
  let w := fun i => fixed (z i)
  let d := fun i => fixed (c i)
  let pair := fun i =>
    (fixed one ⊕ₑ w (9+i) ⊕ₑ a i) ⊗ₑ (fixed one ⊕ₑ w (12+i) ⊕ₑ a (i+3))
      ⊕ₑ w (9+i) ⊗ₑ a i
  let row := pair 0 ⊗ₑ pair 1 ⊗ₑ (fixed one ⊕ₑ w 11 ⊕ₑ a 2)
  let col := factors 9 fun i => fixed one ⊕ₑ w i ⊕ₑ a (5+(i+1)%9)
  let x := factors 6 fun i => a (14+i) ⊕ₑ d i
  let u := (x ⊕ₑ d 6 ⊕ₑ a 14 ⊗ₑ d 7 ⊕ₑ a 15 ⊗ₑ d 8 ⊕ₑ a 14 ⊗ₑ a 15) ⊗ₑ d 9
  let v := d 10 ⊕ₑ a 20 ⊗ₑ d 11 ⊕ₑ a 21 ⊗ₑ d 12 ⊕ₑ a 22 ⊗ₑ d 13 ⊕ₑ a 23 ⊗ₑ d 14
  u ⊗ₑ v ⊗ₑ row ⊗ₑ col

theorem sparse_degree (z c : Nat → E) : (sparse z c).degree = 21 := by rfl
end Sparse

def interval (p : Expr) (i n : Nat) (a : Point) : E :=
  rsum n fun k => p.eval (i+k) a

theorem split (p : Expr) (a : Point) (i m n : Nat) :
    interval p i (m+n) a = add (interval p i m a) (interval p (i+m) n a) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    change add (interval p i (m+n) a) (p.eval (i+(m+n)) a) =
      add _ (add (interval p (i+m) n a) (p.eval (i+m+n) a))
    rw [ih, add_assoc, Nat.add_assoc i]

theorem interval_twist (p : Expr) (a : Point) (i n m : Nat) :
    sqIter (interval p i n a) m = interval p (i+m) n (twist m a) := by
  induction n with
  | zero => exact twist_zero m
  | succ n ih =>
    change sqIter (add (interval p i n a) (p.eval (i+n) a)) m =
      add (interval p (i+m) n (twist m a)) (p.eval (i+m+n) (twist m a))
    rw [twist_add, ih, Expr.covariant, Nat.add_right_comm i n m]

theorem interval_degree (p : Expr) (a b : Point) (i n : Nat) :
    PolyDeg (fun t => interval p i n (line a b t)) p.degree := by
  induction n with
  | zero => exact polyDeg_const zero _
  | succ n ih => exact polyDeg_add ih (p.line_degree a b (i+n))

/-- The verifier accepts twenty arbitrary GF320 coefficients in Newton
    order. Even the choice of the nineteen fixed nodes is immaterial to
    soundness. The executable uses the embedded field elements 2..20. -/
structure Message where
  v : E
  coeff : Fin 20 → E

abbrev Nodes := Nat → E

def newton (nodes : Nodes) (msg : Message) (t : E) (i : Nat) : Nat → E
  | 0 => msg.coeff (Fin.ofNat 20 i)
  | n+1 => add (msg.coeff (Fin.ofNat 20 i))
      (mul (add t (nodes i)) (newton nodes msg t (i+1) n))

theorem newton_degree (nodes : Nodes) (msg : Message) (i n : Nat) :
    PolyDeg (fun t => newton nodes msg t i n) n := by
  induction n generalizing i with
  | zero => exact polyDeg_const _ _
  | succ n ih =>
    have h := polyDeg_mul (polyDeg_add polyDeg_id (polyDeg_const (nodes i) 1)) (ih (i+1))
    rw [Nat.add_comm 1] at h
    exact polyDeg_add (polyDeg_const _ _) h

structure State where
  first : Nat
  a : Point
  claim : E

/-- The factored expression in the terminal arithmetic page. -/
def response (nodes : Nodes) (s : State) (m : Nat) (msg : Message) (t : E) : E :=
  let u := sqIter (add s.claim msg.v) m
  add msg.v (mul t (add (add u msg.v)
    (mul (add one t) (newton nodes msg t 0 19))))

theorem response_degree (nodes : Nodes) (s : State) (m : Nat) (msg : Message) :
    PolyDeg (response nodes s m msg) 21 := by
  exact polyDeg_add (polyDeg_const msg.v 21)
    (polyDeg_mul polyDeg_id (polyDeg_add (polyDeg_const _ 20)
      (polyDeg_mul (polyDeg_add (polyDeg_const one 1) polyDeg_id)
        (newton_degree nodes msg 0 19))))

def target (p : Expr) (s : State) (m : Nat) (t : E) : E :=
  interval p (s.first+m) m (line s.a (twist m s.a) t)

def Correct (p : Expr) (n : Nat) (s : State) : Prop :=
  s.claim = interval p s.first n s.a

def advance (nodes : Nodes) (s : State) (m : Nat) (msg : Message) (t : E) : State :=
  ⟨s.first+m,line s.a (twist m s.a) t,response nodes s m msg t⟩

theorem endpoint_zero (nodes : Nodes) (s : State) (m : Nat) (msg : Message) :
    response nodes s m msg zero = msg.v := by
  simp only [response, zero_mul, add_zero]

theorem endpoint_one (nodes : Nodes) (s : State) (m : Nat) (msg : Message) :
    response nodes s m msg one = sqIter (add s.claim msg.v) m := by
  simp only [response, add_self, zero_mul, add_zero, one_mul]
  rw [add_comm, add_assoc, add_self, add_zero]

/-- Agreement at both endpoints is exactly correctness of the old sum
    and the supplied upper sum. This holds for every quotient, including
    a deliberately malformed one. -/
theorem endpoints_iff (nodes : Nodes) (p : Expr) (s : State) (m : Nat) (msg : Message) :
    (response nodes s m msg zero = target p s m zero ∧
     response nodes s m msg one = target p s m one) ↔
    Correct p (m+m) s ∧ msg.v = interval p (s.first+m) m s.a := by
  rw [endpoint_zero, endpoint_one]
  unfold target Correct
  rw [line_zero, line_one, ← interval_twist, split]
  constructor
  · rintro ⟨v,u⟩
    have h : add s.claim msg.v = interval p s.first m s.a := twist_injective m u
    exact ⟨by rw [← v, ← h, add_assoc, add_self, add_zero], v⟩
  · rintro ⟨h,v⟩
    exact ⟨v, by rw [h,v,add_assoc,add_self,add_zero]⟩

/-- The honest quotient identity suffices at all coins, including
    endpoints. There is no inverse on the verification path. -/
theorem honest_step (nodes : Nodes) (p : Expr) (s : State) (m : Nat) (msg : Message)
    (ok : Correct p (m+m) s) (hv : msg.v = interval p (s.first+m) m s.a)
    (t : E) (hq : mul (mul t (add t one)) (newton nodes msg t 0 19) =
      add (target p s m t) (add msg.v (mul t (add (target p s m one) msg.v)))) :
    Correct p m (advance nodes s m msg t) := by
  have hu := ((endpoints_iff nodes p s m msg).mpr ⟨ok,hv⟩).2
  rw [endpoint_one] at hu
  change response nodes s m msg t = target p s m t
  unfold response
  dsimp only
  rw [hu, left_distrib, ← mul_assoc, add_comm one t, hq, ← add_assoc,
      add_comm (target p s m t), cancel]

private theorem bounded_agreement {f g : E → E} {d : Nat}
    (hf : PolyDeg f d) (hg : PolyDeg g d) (ne : ¬ ∀ t, f t = g t)
    (samples : List E) (uniq : samples.Nodup) :
    (samples.filter fun t => decide (f t = g t)).length ≤ d := by
  obtain ⟨p,hlen,heval⟩ := polyDeg_sub hf hg
  have hiff (t : E) : p.eval t = zero ↔ f t = g t := by
    rw [heval, LawfulIntegralDomain.sub_eq_zero_iff]
  have hnz : ∃ c ∈ p.coeffs, c ≠ zero := by
    apply Classical.byContradiction
    intro h
    apply ne
    intro t
    apply (hiff t).mp
    exact UniPoly.evalCoeffs_eq_zero_of_all_zero t p.coeffs fun c hc =>
      Classical.byContradiction (fun hne => h ⟨c,hc,hne⟩)
  have hs := schwartzZippel_roots_le_deg d p samples uniq hlen hnz
  simp only [hiff] at hs
  exact hs

/-- For any fixed prefix with a false incoming claim, any fixed response,
    and any distinct candidate challenges (including the low 256-bit
    subset), at most 21 challenges turn the claim into a true one. -/
theorem at_most_21 (nodes : Nodes) (p : Expr) (deg : p.degree ≤ 21)
    (s : State) (m : Nat) (msg : Message) (bad : ¬ Correct p (m+m) s)
    (samples : List E) (uniq : samples.Nodup) :
    (samples.filter fun t => decide (response nodes s m msg t = target p s m t)).length ≤ 21 := by
  apply bounded_agreement (response_degree nodes s m msg)
    (polyDeg_mono deg (interval_degree p s.a (twist m s.a) (s.first+m) m)) _ samples uniq
  intro h
  exact bad ((endpoints_iff nodes p s m msg).mp ⟨h zero,h one⟩).1

/-- Newest past challenge first. The prover can adapt to all past
    challenges and the current state, before the next challenge. -/
abbrev Prover := List E → State → Nat → Message

def span : Nat → Nat
  | 0 => 5
  | k+1 => span k + span k

def run (nodes : Nodes) (prover : Prover) (history : List E) (s : State) : List E → State
  | [] => s
  | t::ts => run nodes prover (t::history)
      (advance nodes s (span ts.length) (prover history s (span ts.length)) t) ts

theorem final_index (nodes : Nodes) (prover : Prover) (history : List E)
    (s : State) (ts : List E) :
    (run nodes prover history s ts).first + 5 = s.first + span ts.length := by
  induction ts generalizing s history with
  | nil => rfl
  | cons t ts ih => rw [run, ih, List.length_cons, span]; simp only [advance, Nat.add_assoc]

theorem six_schedule (nodes : Nodes) (prover : Prover) (a : Point) (claim : E)
    (ts : List E) (h : ts.length = 6) :
    [span 5, span 4, span 3, span 2, span 1, span 0] = [160,80,40,20,10,5] ∧
    (run nodes prover [] ⟨0,a,claim⟩ ts).first = 315 := by
  have hi := final_index nodes prover [] ⟨0,a,claim⟩ ts
  rw [h] at hi
  change _ + 5 = 315 + 5 at hi
  exact ⟨rfl, Nat.add_right_cancel hi⟩

/-- An accepting tape counts only if the terminal five terms are recomputed
    from the final point and compared to the final claim. -/
def accepted (nodes : Nodes) (p : Expr) (prover : Prover) (history : List E)
    (s : State) (ts : List E) : Bool :=
  let last := run nodes prover history s ts
  decide (last.claim = interval p last.first 5 last.a)

def tapes (samples : List E) : Nat → List (List E)
  | 0 => [[]]
  | n+1 => samples.flatMap fun t => (tapes samples n).map (t :: ·)

theorem tapes_shape (samples : List E) (k : Nat) :
    (tapes samples k).length = samples.length ^ k ∧
    ∀ ts ∈ tapes samples k, ts.length = k := by
  induction k with
  | zero => simp [tapes]
  | succ k ih =>
    constructor
    · rw [tapes,Nat.pow_succ]
      have aux (xs : List E) :
          (xs.flatMap fun t => (tapes samples k).map (t :: ·)).length = samples.length ^ k * xs.length := by
        induction xs with
        | nil => simp
        | cons t xs h => simp only [List.flatMap_cons,List.length_append,List.length_map,ih.1,h,
            List.length_cons,Nat.mul_succ]; omega
      exact aux samples
    · intro ts h
      rw [tapes,List.mem_flatMap] at h
      obtain ⟨t,_,ht⟩ := h
      obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp ht
      rw [List.length_cons,ih.2 _ hx]

private theorem branch_count (xs : List E) (branches : E → List (List E))
    (hits : List E → Bool) (good : E → Bool) (N bound total : Nat)
    (each : ∀ t, ((branches t).filter hits).length * N ≤
      bound + if good t then total else 0) :
    ((xs.flatMap branches).filter hits).length * N ≤
      xs.length * bound + (xs.filter good).length * total := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have h := each t
    cases hg : good t <;>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
        hg, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.succ_mul, Nat.add_mul] at h ⊢ <;>
      omega

/-- Counting form of the adaptive bound. The bad event is that a false
    claim becomes true in some fold. There is no division and the sample
    set need not be the entire extension field. -/
theorem false_tapes (nodes : Nodes) (p : Expr) (deg : p.degree ≤ 21) (prover : Prover)
    (samples : List E) (uniq : samples.Nodup)
    (history : List E) (s : State) (k : Nat) (bad : ¬Correct p (span k) s) :
    ((tapes samples k).filter (accepted nodes p prover history s)).length * samples.length ≤
      k * 21 * samples.length ^ k := by
  induction k generalizing history s with
  | zero =>
    change s.claim ≠ interval p s.first 5 s.a at bad
    simp [tapes,accepted,run,bad]
  | succ k ih =>
    let msg := prover history s (span k)
    let next := fun t => advance nodes s (span k) msg t
    let lucky := fun t => decide (response nodes s (span k) msg t = target p s (span k) t)
    have few : (samples.filter lucky).length ≤ 21 :=
      at_most_21 nodes p deg s (span k) msg bad samples uniq
    have shape := tapes_shape samples k
    let branches := fun t : E => (tapes samples k).map (t :: ·)
    let hits := accepted nodes p prover history s
    have each (t : E) : ((branches t).filter hits).length * samples.length ≤
        k * 21 * samples.length ^ k + if lucky t then samples.length ^ (k+1) else 0 := by
      by_cases hg : lucky t = true
      · rw [ite_eq_left hg]
        have le := Nat.mul_le_mul_right samples.length (List.length_filter_le hits (branches t))
        simp only [branches,List.length_map,shape.1,← Nat.pow_succ] at le
        exact Nat.le_trans le (Nat.le_add_left _ _)
      · rw [ite_eq_right hg,Nat.add_zero]
        have fail : ¬Correct p (span k) (next t) := by
          intro ok; apply hg; exact decide_eq_true ok
        have eq : ((branches t).filter hits).length =
            ((tapes samples k).filter (accepted nodes p prover (t::history) (next t))).length := by
          unfold branches
          rw [List.filter_map,List.length_map]
          apply congrArg List.length
          apply List.filter_congr
          intro ts hts
          simp only [Function.comp_apply,hits,accepted,run,shape.2 ts hts,next,msg]
        rw [eq]
        exact ih _ _ fail
    rw [tapes]
    refine Nat.le_trans (branch_count samples branches hits lucky _ _ _ each) ?_
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _) ?_
    rw [Nat.pow_succ,Nat.succ_mul k 21,Nat.add_mul (k * 21) 21]
    apply Nat.le_of_eq
    ac_rfl

/-- Cross-multiplied fraction of accepting challenge tapes. The total
    number of tapes is exactly N^6 by tapes_shape. -/
theorem six_false_tapes (nodes : Nodes) (z c : Nat → E) (prover : Prover)
    (samples : List E) (uniq : samples.Nodup)
    (a : Point) (claim : E) (bad : claim ≠ interval (sparse z c) 0 320 a) :
    ((tapes samples 6).filter (accepted nodes (sparse z c) prover [] ⟨0,a,claim⟩)).length *
      samples.length ≤ 126 * samples.length ^ 6 :=
  false_tapes nodes _ (Nat.le_of_eq (sparse_degree z c)) prover samples uniq [] ⟨0,a,claim⟩ 6 bad

/-- Completeness for a prover whose upper answers and quotient identities
    hold on correct inputs. There is no excluded set of honest coins. -/
theorem honest_run (nodes : Nodes) (p : Expr) (prover : Prover)
    (honest : ∀ h s m, Correct p (m+m) s →
      let msg := prover h s m
      msg.v = interval p (s.first+m) m s.a ∧
      ∀ t, mul (mul t (add t one)) (newton nodes msg t 0 19) =
        add (target p s m t) (add msg.v (mul t (add (target p s m one) msg.v))))
    (history : List E) (s : State) (ts : List E)
    (ok : Correct p (span ts.length) s) :
    accepted nodes p prover history s ts = true := by
  induction ts generalizing history s with
  | nil => exact decide_eq_true ok
  | cons t rest ih =>
    have h := honest history s (span rest.length) ok
    exact ih (t :: history) _ (honest_step nodes p s _ _ ok h.1 t (h.2 t))

#assert_std_axioms honest_run
#assert_std_axioms endpoints_iff
#assert_std_axioms honest_step
#assert_std_axioms at_most_21
#assert_std_axioms six_schedule
#assert_std_axioms six_false_tapes

end Dreggference.Evm.PhiInterval
