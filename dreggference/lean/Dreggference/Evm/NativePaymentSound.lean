-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistMleAlgebra

/-!
Interactive algebraic reduction for the S03 and ExitP prefixes. Arbitrary messages may depend
on the whole preceding public transcript. A fixed trace and an exact opening
are the commitment interface. See docs/notes/p3-native-soundness.md.
-/
namespace Dreggference.Evm.NativePaymentSound
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- Split the challenge tape without giving the prefix prover any future draws. -/
def stage (n : Nat) (f : List R → List R → Bool) (t : List R) :=
  f (t.take n) (t.drop n)

def Bound (S : List R) (n d : Nat) (f : List R → Bool) :=
  ((tuples S n).filter f).length * S.length ≤ d * S.length ^ n

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem chain {S : List R} {n k d e : Nat} {bad : List R → Bool}
    {f : List R → List R → Bool} (h : Bound S n d bad)
    (next : ∀ p, p.length = n → bad p = false → Bound S k e (f p)) :
    Bound S (n+k) (d+e) (stage n f) := by
  apply count_compose S n k d e bad _ h
  intro p hp hbad
  have hl := tuples_length S n p hp
  have heq : (fun s => stage n f (p ++ s)) = f p := by
    funext s
    simp only [stage, ← hl, List.take_left, List.drop_left]
  rw [heq]
  exact next p hl hbad

omit [DecidableEq R] in
theorem single {S : List R} {d : Nat} {p : R → Bool}
    (h : (S.filter p).length ≤ d) :
    Bound S 1 d (fun t => p (t.headD zero)) := by
  have heq : tuples S 1 = S.map (fun x => [x]) := by
    clear h
    induction S with
    | nil => rfl
    | cons x xs ih => simp [tuples] at *; exact ih
  unfold Bound
  rw [heq, List.filter_map, List.length_map, Nat.pow_one]
  exact Nat.mul_le_mul_right _ h

structure Endpoint (R : Type) where
  a : R
  b : R
  c : R
  m : R
  deriving DecidableEq

def abc (x : Endpoint R) (g : R) := add x.a (mul g (add x.b (mul g x.c)))
def project (x : Endpoint R) (g e : R) := add (abc x g) (mul e x.m)
def residual (x : Endpoint R) := add (mul x.a x.b) x.c
def terminal (x : Endpoint R) (w : R) := add x.m (mul w (residual x))

/-- The prover sends only a,b,c before the two projection challenges. -/
def infer (s w : R) (t : R × R × R) : Endpoint R :=
  ⟨t.1, t.2.1, t.2.2, add s (mul w (add (mul t.1 t.2.1) t.2.2))⟩

omit [DecidableEq R] in
theorem infer_terminal (two : ∀ x : R, add x x = zero) (s w : R) (t : R × R × R) :
    terminal (infer s w t) w = s := by
  simp only [terminal, infer, residual, add_assoc, two, add_zero]

private theorem collision (S : List R) (hS : S.Nodup) (x y : UniPoly R) (d : Nat)
    (len : (x.sub y).coeffs.length ≤ d + 1)
    (nz : ∃ c ∈ (x.sub y).coeffs, c ≠ zero) :
    (S.filter fun r => decide (x.eval r = y.eval r)).length ≤ d := by
  simpa only [UniPoly.eval_sub, LawfulIntegralDomain.sub_eq_zero_iff] using
    schwartzZippel_roots_le_deg d (x.sub y) S hS len nz

def gammaBad (x y : Endpoint R) (g : R) := decide (abc x g = abc y g ∧ x.m = y.m)

theorem gamma_bound (S : List R) (hS : S.Nodup) (x y : Endpoint R) (h : x ≠ y) :
    Bound S 1 2 (fun t => gammaBad x y (t.headD zero)) := by
  apply single
  by_cases hm : x.m = y.m
  · have hn : ∃ c ∈ ([sub x.a y.a, sub x.b y.b, sub x.c y.c]), c ≠ zero := by
      by_cases ha : x.a = y.a
      · by_cases hb : x.b = y.b
        · have hc : x.c ≠ y.c := by
            intro eq
            cases x; cases y
            simp_all
          exact ⟨sub x.c y.c, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hc⟩
        exact ⟨sub x.b y.b, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hb⟩
      exact ⟨sub x.a y.a, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp ha⟩
    refine Nat.le_trans (length_filter_mono S _ _ ?_)
      (collision S hS ⟨[x.a,x.b,x.c]⟩ ⟨[y.a,y.b,y.c]⟩ 2 (by exact Nat.le_refl _) hn)
    intro r _ hr
    apply decide_eq_true
    simpa only [abc, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero] using
      (of_decide_eq_true hr).1
  · rw [List.filter_eq_nil_iff.mpr (fun _ _ h => hm (of_decide_eq_true h).2)]
    exact Nat.zero_le _

theorem eta_bound (S : List R) (hS : S.Nodup) (x y : Endpoint R) (g : R)
    (h : gammaBad x y g = false) :
    Bound S 1 1 (fun t => decide (project x g (t.headD zero) = project y g (t.headD zero))) := by
  apply single (p := fun e => decide (project x g e = project y g e))
  have hn : ∃ c ∈ ([sub (abc x g) (abc y g), sub x.m y.m]), c ≠ zero := by
    by_cases hm : x.m = y.m
    · have ha : abc x g ≠ abc y g := by
        intro he
        simp [gammaBad, he, hm] at h
      exact ⟨sub (abc x g) (abc y g), by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp ha⟩
    exact ⟨sub x.m y.m, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hm⟩
  refine Nat.le_trans (length_filter_mono S _ _ ?_)
    (collision S hS ⟨[abc x g,x.m]⟩ ⟨[abc y g,y.m]⟩ 1 (by exact Nat.le_refl _) hn)
  intro r _ hr
  apply decide_eq_true
  simpa only [project, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero] using
    of_decide_eq_true hr

/-- A compact message omits the linear coefficient. -/
structure Packet (R : Type) where
  c0 : R
  hi : List R

def expand (p : Packet R) (s : R) : UniPoly R :=
  ⟨p.c0 :: add s (UniPoly.evalCoeffs p.hi one) :: p.hi⟩

omit [DecidableEq R] in
theorem expand_sum (two : ∀ x : R, add x x = zero) (p : Packet R) (s : R) :
    add ((expand p s).eval zero) ((expand p s).eval one) = s := by
  simp only [expand, UniPoly.eval, UniPoly.evalCoeffs, zero_mul, add_zero, one_mul,
    add_assoc, two]
  rw [← add_assoc, two, zero_add]

omit [DecidableEq R] in
theorem expand_shift (p : Packet R) (s k t : R) :
    (expand p (add s k)).eval t = add ((expand p s).eval t) (mul t k) := by
  simp only [expand, UniPoly.eval, UniPoly.evalCoeffs, left_distrib, add_assoc]
  rw [add_comm (mul t k), add_assoc]

/-- The adjustment can be postponed until the terminal check. -/
def run (f : List R → Packet R) : List R → R → List R → R
  | _, s, [] => s
  | pref, s, t :: ts => run f (pref ++ [t]) ((expand (f pref) s).eval t) ts

def scale : List R → R
  | [] => one
  | t :: ts => mul (scale ts) t

omit [DecidableEq R] in
theorem postpone (f : List R → Packet R) (pref : List R) (s k : R) (ts : List R) :
    run f pref (add s k) ts = add (run f pref s ts) (mul (scale ts) k) := by
  induction ts generalizing pref s k with
  | nil => simp [run, scale, one_mul]
  | cons t ts ih => rw [run, expand_shift, ih, run, scale, mul_assoc]

/-- Rolling zero-sum blinding term. Its per-coordinate packets use claim zero. -/
def blind (p : Nat → Packet R) : Nat → R → List R → R
  | _, s, [] => s
  | i, s, t :: ts => blind p (i+1) (add (mul s t) ((expand (p i) zero).eval t)) ts

def boolSum (f : List R → R) : Nat → R
  | 0 => f []
  | n+1 => add (boolSum (fun ts => f (zero :: ts)) n) (boolSum (fun ts => f (one :: ts)) n)

omit [DecidableEq R] in
theorem blind_sum (two : ∀ x : R, add x x = zero) (p : Nat → Packet R)
    (i : Nat) (s : R) (n : Nat) : boolSum (blind p i s) n = s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp only [boolSum, blind]
    rw [ih, ih, add_add_add_comm, expand_sum two, mul_zero, mul_one, zero_add, add_zero]

def gateDeg (i : Nat) := if i = 0 then 5 else 3
def wireDeg (i : Nat) := if i = 0 then 1 else 2

/-- Indexing here puts the share selector in the low bit. The physical
    commitment puts it last, so its opening point needs that permutation. -/
def logical (z : Nat → R) (i : Nat) := add (z (2*i)) (z (2*i+1))

structure Program (R : Type) where
  gates : (Nat → R) → Nat → R × R × R
  mu : (Nat → R) → R × R × R
  masks : (Nat → R) → Nat → Packet R
  weight : List R → R → R → Nat → R
  constant : List R → R → R → R

def defect (P : Program R) (z : Nat → R) (i : Nat) :=
  let t := P.gates (logical z) i
  add (mul t.1 t.2.1) t.2.2

def actual (P : Program R) (z : Nat → R) (u : List R) : Endpoint R :=
  let t := P.gates (logical z)
  let b := P.mu (logical z)
  let x := u.headD zero
  let l := add (mul x x) x
  ⟨add (mle (fun i => (t i).1) u) (mul l b.1),
   add (mle (fun i => (t i).2.1) u) (mul l b.2.1),
   add (mle (fun i => (t i).2.2) u) (mul l b.2.2),
   blind (P.masks (logical z)) 0 zero u⟩

def eqWeight : List R → List R → R
  | r :: rs, t :: ts => mul (add one (add r t)) (eqWeight rs ts)
  | _, _ => one

def dup (w : Nat → R) : Factor R := ⟨fun i => w (i/2), fun i => decide (i ≠ 0)⟩
def wiring (w z : Nat → R) : List (Term R) := [(one, [dup w, Factor.full z])]

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem dup_valid (w : Nat → R) : (dup w).Valid := by
  intro i hi a b hb
  simp [dup] at hi
  subst i
  simp [dup] at hb ⊢
  congr 1
  omega

omit [DecidableEq R] in
theorem wiring_valid (w z : Nat → R) : TermsValid (wiring w z) := by
  intro t ht f hf
  simp [wiring] at ht
  subst t
  simp at hf
  rcases hf with rfl | rfl
  · exact dup_valid w
  · exact Factor.full_valid z

omit [DecidableEq R] in
theorem wiring_degree (w z : Nat → R) (t : Term R) (ht : t ∈ wiring w z) (i : Nat) :
    termDeg t i ≤ wireDeg i := by
  simp [wiring] at ht
  subst t
  by_cases h : i = 0 <;> simp [termDeg, wireDeg, dup, Factor.full, h]

omit [DecidableEq R] in
theorem wiring_sum (w z : Nat → R) (n : Nat) :
    cubeSum (wiring w z) (n+1) = sumTo (fun i => mul (w i) (logical z i)) (2^n) := by
  unfold cubeSum
  rw [Nat.pow_succ, Nat.mul_comm _ 2, sumTo_double, ← sumTo_add]
  apply sumTo_congr
  intro i _
  simp only [wiring, evalTerms, prodAt, dup, Factor.full, mul_one, one_mul,
    add_zero, logical, left_distrib]
  rw [show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega]

structure Stream (R : Type) (D : Nat → Nat) where
  send : List R → Packet R
  degree : ∀ p, (send p).hi.length + 1 ≤ D p.length

omit [DecidableEq R] in
theorem run_snoc (f : List R → Packet R) (pref : List R) (s t : R) (ts : List R) :
    run f pref s (ts ++ [t]) =
      (expand (f (pref ++ ts)) (run f pref s ts)).eval t := by
  induction ts generalizing pref s with
  | nil => simp [run]
  | cons x xs ih => simp only [List.cons_append, run, ih, List.append_assoc, List.nil_append]

variable {D : Nat → Nat}

def Stream.full (f : Stream R D) (s : R) (p : List R) :=
  expand (f.send p) (run f.send [] s p)

theorem sc_exact (two : ∀ x : R, add x x = zero) (f : Stream R D) (s : R) (t : List R) :
    scRun (f.full s) D [] s t = some (run f.send [] s t) := by
  rw [← List.reverse_reverse t]
  generalize t.reverse = ts
  induction ts with
  | nil => rfl
  | cons x tail ih =>
    rw [List.reverse_cons]
    let p := tail.reverse
    rw [scRun_snoc, ih, run_snoc, List.nil_append]
    have hlen : (f.full s p).coeffs.length ≤ D p.length + 1 :=
      Nat.add_le_add_right (f.degree p) 1
    rw [scStep, ite_eq_left ⟨hlen, expand_sum two _ _⟩]
    rfl

theorem reduction (two : ∀ x : R, add x x = zero) (S : List R) (hS : S.Nodup)
    (n : Nat) (ts : List (Term R)) (valid : TermsValid ts)
    (deg : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D i) (f : Stream R D)
    (s : R) (hne : s ≠ cubeSum ts n) (endVal : List R → R)
    (endpoint : ∀ u, u.length = n → evalMle ts u = endVal u) :
    Bound S n (degSum D 0 n) (fun u => decide (run f.send [] s u = endVal u)) := by
  unfold Bound
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_))
    (sumcheck_sound_terms S hS n ts valid D deg (f.full s) s hne)
  intro u hu hr
  apply decide_eq_true
  rw [sc_exact two, endpoint u (tuples_length S n u hu), of_decide_eq_true hr]

/- The sum over a Boolean cube in little-endian index order. -/
omit [DecidableEq R] in
theorem cube_index (f : List R → R) (g : Nat → R) (n : Nat)
    (h : ∀ bs : List Bool, bs.length = n → f (bs.map bitVal) = g (bitIndex bs)) :
    boolSum f n = sumTo g (2^n) := by
  induction n generalizing f g with
  | zero => simpa only [Nat.pow_zero, sumTo, zero_add, boolSum, bitIndex, List.map_nil] using h [] rfl
  | succ n ih =>
    rw [boolSum, Nat.pow_succ, Nat.mul_comm, sumTo_double]
    congr 1
    · apply ih
      intro bs hb
      simpa [bitIndex, bitVal] using h (false :: bs) (by simp [hb])
    · apply ih
      intro bs hb
      simpa [bitIndex, bitVal, Nat.add_comm] using h (true :: bs) (by simp [hb])

omit [DecidableEq R] in
theorem cube_add (f g : List R → R) (n : Nat) :
    boolSum (fun x => add (f x) (g x)) n = add (boolSum f n) (boolSum g n) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [boolSum, ih]; rw [add_add_add_comm]

omit [DecidableEq R] in
theorem eq_bits (two : ∀ x : R, add x x = zero) (r : List R) (bs : List Bool) (len : bs.length = r.length) :
    eqWeight r (bs.map bitVal) = eqTab r (bitIndex bs) := by
  induction r generalizing bs with
  | nil => cases bs <;> rfl
  | cons a r ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have neg_a : neg a = a := add_right_cancel (by rw [add_left_neg, two])
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases b <;> simp [eqWeight, eqTab, bitIndex, bitVal, ih bs len, add_zero, sub_eq_add_neg, neg_a]
      rw [add_comm a, ← add_assoc, two, zero_add, show (1 + 2 * bitIndex bs) / 2 = bitIndex bs by omega]

def target (P : Program R) (z : Nat → R) (r u : List R) :=
  terminal (actual P z u) (eqWeight r u)

omit [DecidableEq R] in
theorem gate_sum (two : ∀ x : R, add x x = zero) (P : Program R) (z : Nat → R)
    (r : List R) : boolSum (target P z r) r.length = mle (defect P z) r := by
  let m := blind (P.masks (logical z)) 0 zero
  let g := fun u => mul (eqWeight r u) (residual (actual P z u))
  change boolSum (fun u => add (m u) (g u)) r.length = _
  rw [cube_add, show boolSum m r.length = zero from blind_sum two _ _ _ _, zero_add,
      ← sum_eq_mul_eq_mle]
  apply cube_index
  intro bs len
  unfold g
  rw [eq_bits two r bs len]
  have h : add (mul ((bs.map bitVal).headD (zero : R)) ((bs.map bitVal).headD zero))
      ((bs.map bitVal).headD zero) = zero := by
    cases bs with
    | nil => simp [zero_mul, two]
    | cons b bs => cases b <;> simp [bitVal, zero_mul, one_mul, two]
  simp only [residual, actual, defect, h, zero_mul, add_zero, mle_bits]

section Degrees
omit [DecidableEq R]
def Deg (d : Nat) (f : R → R) : Prop :=
  ∃ p : UniPoly R, p.coeffs.length ≤ d+1 ∧ ∀ x, p.eval x = f x

variable {d k : Nat} {f g : R → R}

theorem dc (c : R) : Deg 0 (fun _ : R => c) :=
  ⟨⟨[c]⟩, by exact Nat.le_refl _, fun x => by simp [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero]⟩

theorem dx : Deg 1 (fun x : R => x) :=
  ⟨⟨[zero, one]⟩, by exact Nat.le_refl _, fun x => by
    simp [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, mul_one, zero_add, add_zero]⟩

theorem Deg.up (hf : Deg d f) (h : d ≤ k) : Deg k f := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p, by omega, he⟩

theorem Deg.plus (hf : Deg d f) (hg : Deg k g) :
    Deg (max d k) (fun x => add (f x) (g x)) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hx⟩ := hg
  refine ⟨p.add q, ?_, fun x => by rw [UniPoly.eval_add, he, hx]⟩
  exact Nat.le_trans (UniPoly.addCoeffs_length_le _ _) (by omega)

theorem Deg.times (hf : Deg d f) (hg : Deg k g) :
    Deg (d+k) (fun x => mul (f x) (g x)) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hx⟩ := hg
  refine ⟨p.mul q, ?_, fun x => by rw [UniPoly.eval_mul, he, hx]⟩
  exact Nat.le_trans (UniPoly.mulCoeffs_length_le hp hq) (by omega)

theorem dmle (v : Nat → R) (p s : List R) : Deg 1 (fun x => mle v (p ++ x :: s)) := by
  induction p generalizing v with
  | cons a p ih => exact ih (foldLow v a)
  | nil =>
    change Deg 1 (fun x => mle (fun j => add (v (2*j)) (mul x (sub (v (2*j+1)) (v (2*j))))) s)
    simp only [mle_add, mle_scale]
    exact (dc _).plus (dx.times (dc _))

theorem deq (r p s : List R) : Deg 1 (fun x => eqWeight r (p ++ x :: s)) := by
  induction p generalizing r with
  | nil =>
    cases r with
    | nil => exact (dc _).up (by decide)
    | cons a r => exact ((dc _).plus ((dc a).plus dx)).times (dc _)
  | cons b p ih =>
    cases r with
    | nil => exact (dc _).up (by decide)
    | cons a r => exact (dc _).times (ih r)

theorem dblind_tail (m : Nat → Packet R) (i : Nat) (s : List R) (hf : Deg d f) :
    Deg d (fun x => blind m i (f x) s) := by
  induction s generalizing i f with
  | nil => exact hf
  | cons t ts ih =>
    apply ih (i+1) (f := fun x => add (mul (f x) t) ((expand (m i) zero).eval t))
    exact ((hf.times (dc t)).plus (dc _)).up (by omega)

theorem dblind (m : Nat → Packet R) (p s : List R) (i : Nat) (a : R)
    (h : (m (i+p.length)).hi.length + 1 ≤ d) (hd : 1 ≤ d) :
    Deg d (fun x => blind m i a (p ++ x :: s)) := by
  induction p generalizing i a with
  | cons b p ih =>
    apply ih (i+1) (add (mul a b) ((expand (m i) zero).eval b))
    rw [show i+1+p.length = i+(b::p).length by simp; omega]
    exact h
  | nil =>
    have hp : Deg d (fun x => (expand (m i) zero).eval x) :=
      ⟨expand (m i) zero, Nat.add_le_add_right h 1, fun _ => rfl⟩
    exact dblind_tail m (i+1) s (((dc a).times dx).plus hp |>.up (by omega))

def masked (v : Nat → R) (b : R) (u : List R) :=
  let x := u.headD zero
  add (mle v u) (mul (add (mul x x) x) b)

theorem dmasked (v : Nat → R) (b : R) (p s : List R) :
    Deg (if p.length = 0 then 2 else 1) (fun x => masked v b (p ++ x :: s)) := by
  cases p with
  | nil => exact (dmle v [] s).plus (((dx.times dx).plus dx).times (dc b))
  | cons a p => exact (dmle v (a::p) s).plus (dc (mul (add (mul a a) a) b))

theorem dtarget (P : Program R) (z : Nat → R) (r p s : List R)
    (h : (P.masks (logical z) p.length).hi.length + 1 ≤ gateDeg p.length) :
    Deg (gateDeg p.length) (fun x => target P z r (p ++ x :: s)) := by
  let t := P.gates (logical z)
  let b := P.mu (logical z)
  have ha := dmasked (fun i => (t i).1) b.1 p s
  have hb := dmasked (fun i => (t i).2.1) b.2.1 p s
  have hc := dmasked (fun i => (t i).2.2) b.2.2 p s
  have hm := dblind (P.masks (logical z)) p s 0 zero (d := gateDeg p.length)
    (by simpa using h) (by unfold gateDeg; split <;> decide)
  exact (hm.plus ((deq r p s).times ((ha.times hb).plus hc))).up
    (by unfold gateDeg; split <;> decide)

theorem dcube (F : R → List R → R) (n : Nat)
    (h : ∀ s, Deg d (fun x => F x s)) : Deg d (fun x => boolSum (F x) n) := by
  induction n generalizing F with
  | zero => exact h []
  | succ n ih =>
    exact ((ih (fun x s => F x (zero::s)) (fun s => h _)).plus
      (ih (fun x s => F x (one::s)) (fun s => h _))).up (by omega)

end Degrees

/-- Remaining algebraic obligations for the fixed compiler. -/
structure Laws (P : Program R) (z : Nat → R) (n : Nat := 22) : Prop where
  masks : ∀ i, i < n → (P.masks (logical z) i).hi.length + 1 ≤ gateDeg i
  transpose : ∀ u : List R, u.length = n → ∀ g e,
    add (project (actual P z u) g e) (P.constant u g e) =
      sumTo (fun i => mul (P.weight u g e i) (logical z i)) (2^n)

structure Strategy (R : Type) where
  gates : List R → Stream R gateDeg
  endpoint : List R → List R → R × R × R
  wire : List R → List R → R → R → Stream R wireDeg

def claim (A : Strategy R) (r u : List R) :=
  infer (run (A.gates r).send [] zero u) (eqWeight r u) (A.endpoint r u)

def closeAt (P : Program R) (A : Strategy R) (r u : List R)
    (g e : R) (v : List R) (y : R) : Bool :=
  let base := run (A.wire r u g e).send [] (project (claim A r u) g e) v
  let k := P.constant u g e
  decide (add base (mul (scale v) k) = mul (mle (dup (P.weight u g e)).tab v) y)

def close (P : Program R) (z : Nat → R) (A : Strategy R) (r u : List R)
    (g e : R) (v : List R) : Bool :=
  closeAt P A r u g e v (mle z v)

def accept (P : Program R) (z : Nat → R) (A : Strategy R) (n : Nat := 22) : List R → Bool :=
  stage n fun r => stage n fun u => stage 1 fun gs => stage 1 fun es =>
    close P z A r u (gs.headD zero) (es.headD zero)

variable {S : List R} {P : Program R} {z : Nat → R} {n : Nat}

theorem wire_bound (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z n) (A : Strategy R) (r u : List R) (hu : u.length = n) (g e : R)
    (wrong : project (claim A r u) g e ≠ project (actual P z u) g e) :
    Bound S (n+1) (degSum wireDeg 0 (n+1)) (close P z A r u g e) := by
  let w := P.weight u g e
  let s := project (claim A r u) g e
  let k := P.constant u g e
  have hne : add s k ≠ cubeSum (wiring w z) (n+1) := by
    rw [wiring_sum, ← law.transpose u hu g e]
    exact fun h => wrong (add_right_cancel h)
  have h := reduction two S hS (n+1) _ (wiring_valid w z) (wiring_degree w z)
    (A.wire r u g e) _ hne (fun v => mul (mle (dup w).tab v) (mle z v))
    (fun v _ => by simp [wiring, evalMle, prodMle, Factor.full, one_mul, mul_one, add_zero])
  simp only [postpone] at h
  exact h

theorem gate_bound (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z n) (A : Strategy R) (r : List R) (hr : r.length = n)
    (hne : mle (defect P z) r ≠ zero) :
    Bound S n (degSum gateDeg 0 n) (fun u => decide (run (A.gates r).send [] zero u = target P z r u)) := by
  let T := fun p : List R => boolSum (fun s => target P z r (p ++ s)) (n - p.length)
  have hd : ∀ p : List R, p.length < n → Deg (gateDeg p.length) (fun x => T (p ++ [x])) := by
    intro p hp
    unfold T
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton]
    exact dcube (fun x s => target P z r (p ++ x :: s)) _
      (fun s => dtarget P z r p s (law.masks _ hp))
  let G := fun p : List R =>
    if hp : p.length < n then Classical.choose (hd p hp) else (⟨[]⟩ : UniPoly R)
  have spec : ∀ p : List R, p.length < n →
      (G p).coeffs.length ≤ gateDeg p.length + 1 ∧ ∀ x, (G p).eval x = T (p ++ [x]) := by
    intro p hp
    unfold G
    rw [dite_eq_left hp]
    exact Classical.choose_spec (hd p hp)
  have hsum : ∀ p : List R, p.length < n →
      T p = add (T (p ++ [zero])) (T (p ++ [one])) := by
    intro p hp
    unfold T
    rw [show n - p.length = (n - (p.length + 1)) + 1 by omega, boolSum]
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
  have hf : zero ≠ T [] := by
    change zero ≠ boolSum (fun s => target P z r ([] ++ s)) n
    simp only [List.nil_append, ← hr, gate_sum two]
    exact Ne.symm hne
  have h := sumcheck_sound S hS n gateDeg T G (fun p x hp => (spec p hp).2 x)
    (fun p hp => (spec p hp).1) hsum ((A.gates r).full zero) zero hf
  unfold Bound
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) h
  intro u hu hacc
  apply decide_eq_true
  rw [sc_exact two, of_decide_eq_true hacc]
  simp only [T, tuples_length S n u hu, Nat.sub_self, boolSum, List.append_nil]

/-- Once m is fixed, gamma and eta cannot both incur a root loss.
    A matching m makes eta irrelevant. A different m leaves a nonzero
    linear coefficient in eta for every gamma. -/
theorem projection {k d : Nat} (hS : S.Nodup) (x y : Endpoint R) (hne : x ≠ y)
    (f : R → R → List R → Bool)
    (next : ∀ g e, project x g e ≠ project y g e → Bound S k d (f g e)) :
    Bound S (1+(1+k)) (2+d) (stage 1 fun gs => stage 1 fun es => f (gs.headD zero) (es.headD zero)) := by
  have empty (d : Nat) : Bound S 1 d (fun _ => false) := by
    unfold Bound
    rw [List.filter_eq_nil_iff.mpr (fun _ _ h => Bool.false_ne_true h)]
    simp
  by_cases hm : x.m = y.m
  · refine chain (k := 1+k) (e := d) (gamma_bound S hS _ _ hne) ?_
    intro gs _ hg
    rw [← Nat.zero_add d]
    refine chain (k := k) (e := d) (empty 0) ?_
    intro es _ _
    apply next
    intro hp
    unfold project at hp
    rw [hm] at hp
    have h := add_right_cancel hp
    exact (of_decide_eq_false hg) ⟨h, hm⟩
  · rw [show 2+d = 1+(1+d) by omega]
    refine chain (k := 1+k) (e := 1+d) (empty 1) ?_
    intro gs _ _
    have hg : gammaBad x y (gs.headD zero) = false := by simp [gammaBad, hm]
    refine chain (k := k) (e := d) (eta_bound S hS _ _ _ hg) ?_
    intro es _ he
    exact next _ _ (of_decide_eq_false he)

/-- Two n-coordinate gate points, two projections, and n+1 wiring draws. -/
def draws (n : Nat) := n + (n + (1 + (1 + (n+1))))

/-- Count the two projection draws together, using the worst of their cases. -/
def numerator (n : Nat) := n + (degSum gateDeg 0 n + (2 + degSum wireDeg 0 (n+1)))

/-- Adaptive interactive soundness of the direct algebraic prefix, conditional
    on the stated compiler laws and one exact committed evaluation. -/
theorem prefix_sound (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z n) (A : Strategy R) (bad : ∃ i, i < 2^n ∧ defect P z i ≠ zero) :
    Bound S (draws n) (numerator n) (accept P z A n) := by
  unfold draws numerator accept
  refine chain (bad := fun r => decide (mle (defect P z) r = zero))
    (n := n) (d := n) (mle_zero_count S hS _ _ bad) ?_
  intro r hr hbad
  refine chain (gate_bound two hS law A r hr (of_decide_eq_false hbad)) ?_
  intro u hu hgate
  have wrong : claim A r u ≠ actual P z u := by
    intro heq
    apply of_decide_eq_false hgate
    unfold target
    rw [← heq, claim, infer_terminal two]
  exact projection hS _ _ wrong (close P z A r u) (wire_bound two hS law A r u hu)

/-- A prover can propose a value after seeing all draws. The PCS may
    also have private or public coins of its own, fixed for this count. -/
structure Opening (R : Type) where
  value : List R → R
  verified : List R → Bool

def authenticated (P : Program R) (A : Strategy R) (O : Opening R) (n : Nat := 22) : List R → Bool := fun t =>
  O.verified t && (stage n fun r => stage n fun u => stage 1 fun gs =>
    stage 1 fun es v => closeAt P A r u (gs.headD zero) (es.headD zero) v (O.value t)) t

def falseOpening (z : Nat → R) (O : Opening R) (n : Nat := 22) : List R → Bool := fun t =>
  O.verified t && decide (O.value t ≠ mle z (t.drop (n+n+1+1)))

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem count_union (a b c : R → Bool) (h : ∀ x, a x = true → b x = true ∨ c x = true)
    (xs : List R) : (xs.filter a).length ≤ (xs.filter b).length + (xs.filter c).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    cases ha : a x <;> cases hb : b x <;> cases hc : c x <;>
      simp [ha, hb, hc] at this ⊢ <;> omega

/-- The opening error is charged additively. No independence between the
    opening error and either sumcheck is assumed. -/
theorem prefix_or_pcs (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z n) (A : Strategy R) (O : Opening R)
    (bad : ∃ i, i < 2^n ∧ defect P z i ≠ zero) :
    ((tuples S (draws n)).filter (authenticated P A O n)).length * S.length ≤
      numerator n * S.length ^ draws n + ((tuples S (draws n)).filter (falseOpening z O n)).length * S.length := by
  have hs := prefix_sound two hS law A bad
  have hu := count_union (authenticated P A O n) (accept P z A n) (falseOpening z O n)
    (fun t h => by
      obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : O.value t = mle z (t.drop (n+n+1+1))
      · left
        simp only [accept, stage, close, List.drop_drop]
        simp only [stage, he, List.drop_drop] at hc
        exact hc
      · exact Or.inr (Bool.and_eq_true_iff.mpr ⟨hv, decide_eq_true he⟩)) (tuples S (draws n))
  refine Nat.le_trans (Nat.mul_le_mul_right S.length hu) ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right hs _

theorem native_sound (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z) (A : Strategy R) (bad : ∃ i, i < 2^22 ∧ defect P z i ≠ zero) :
    Bound S 69 137 (accept P z A) :=
  prefix_sound two hS law A bad

theorem native_or_pcs (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z) (A : Strategy R) (O : Opening R)
    (bad : ∃ i, i < 2^22 ∧ defect P z i ≠ zero) :
    ((tuples S 69).filter (authenticated P A O)).length * S.length ≤
      137 * S.length ^ 69 + ((tuples S 69).filter (falseOpening z O)).length * S.length :=
  prefix_or_pcs two hS law A O bad

theorem exit_sound (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z 20) (A : Strategy R) (bad : ∃ i, i < 2^20 ∧ defect P z i ≠ zero) :
    Bound S 63 125 (accept P z A 20) :=
  prefix_sound two hS law A bad

theorem exit_or_pcs (two : ∀ x : R, add x x = zero) (hS : S.Nodup)
    (law : Laws P z 20) (A : Strategy R) (O : Opening R)
    (bad : ∃ i, i < 2^20 ∧ defect P z i ≠ zero) :
    ((tuples S 63).filter (authenticated P A O 20)).length * S.length ≤
      125 * S.length ^ 63 + ((tuples S 63).filter (falseOpening z O 20)).length * S.length :=
  prefix_or_pcs two hS law A O bad

end Dreggference.Evm.NativePaymentSound
#print axioms Dreggference.Evm.NativePaymentSound.native_or_pcs
#print axioms Dreggference.Evm.NativePaymentSound.exit_or_pcs
