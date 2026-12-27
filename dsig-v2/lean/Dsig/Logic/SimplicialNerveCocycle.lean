import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Interval maxima on the nerve of a finite ordinal

The tie convention for a planar Cartesian tree is part of its specification.
Equal priorities extend a subtree to the left only.
-/

namespace Dsig.Logic.SimplicialNerveCocycle
set_option autoImplicit false

@[ext] structure Simplex (n q : Nat) where
  v : Fin (q + 1) → Fin n
  mono : ∀ i j, i ≤ j → v i ≤ v j

variable {n q : Nat}

private def skip (i : Fin (q + 2)) (k : Fin (q + 1)) : Fin (q + 2) :=
  ⟨if k.val < i.val then k.val else k.val + 1, by split <;> omega⟩

private def repeatAt (i : Fin (q + 1)) (k : Fin (q + 2)) : Fin (q + 1) :=
  ⟨if k.val ≤ i.val then k.val else k.val - 1, by split <;> omega⟩

def face (i : Fin (q + 2)) (s : Simplex n (q + 1)) : Simplex n q :=
  ⟨fun k => s.v (skip i k), fun _ _ h => s.mono _ _ (by
    simp only [Fin.le_def, skip]; (repeat' split) <;> omega)⟩

def degen (i : Fin (q + 1)) (s : Simplex n q) : Simplex n (q + 1) :=
  ⟨fun k => s.v (repeatAt i k), fun _ _ h => s.mono _ _ (by
    simp only [Fin.le_def, repeatAt]; (repeat' split) <;> omega)⟩

local macro "index_identity" : tactic => `(tactic| (
  apply Simplex.ext
  funext k
  simp only [face, degen]
  congr 1
  apply Fin.ext
  simp only [skip, repeatAt, Fin.val_castSucc, Fin.val_succ]
  (repeat' split) <;> omega))

theorem face_comp_face (s : Simplex n (q+2)) (i j : Fin (q+2)) (h : i ≤ j) :
    face i (face j.succ s) = face j (face i.castSucc s) := by index_identity
#assert_std_axioms face_comp_face

theorem degen_comp_degen (s : Simplex n q) (i j : Fin (q+1)) (h : i ≤ j) :
    degen i.castSucc (degen j s) = degen j.succ (degen i s) := by index_identity
#assert_std_axioms degen_comp_degen

theorem face_comp_degen (s : Simplex n q) (i : Fin (q+1)) :
    face i.castSucc (degen i s) = s ∧ face i.succ (degen i s) = s := by
  constructor <;> index_identity
#assert_std_axioms face_comp_degen

theorem face_comp_degen_lt (s : Simplex n (q+1)) (i : Fin (q+2)) (j : Fin (q+1))
    (h : i.val ≤ j.val) :
    face i.castSucc (degen j.succ s) = degen j (face i s) := by index_identity
#assert_std_axioms face_comp_degen_lt

theorem face_comp_degen_gt (s : Simplex n (q+1)) (i : Fin (q+2)) (j : Fin (q+1))
    (h : j.val < i.val) :
    face i.succ (degen j.castSucc s) = degen j (face i s) := by index_identity
#assert_std_axioms face_comp_degen_gt

def val (A : Array Nat) (i : Nat) : Nat := A[i]?.getD 0

/-- The root of the interval starting at a with d+1 elements. -/
def peak (A : Array Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | d+1 =>
    let i := peak A a d
    if val A i ≤ val A (a+d+1) then a+d+1 else i

structure Dominates (A : Array Nat) (a b i : Nat) : Prop where
  lo : a ≤ i
  hi : i ≤ b
  weak : ∀ k, a ≤ k → k ≤ b → val A k ≤ val A i
  strict : ∀ k, i < k → k ≤ b → val A k < val A i

variable {A : Array Nat} {i j a b : Nat}

theorem peak_spec (A : Array Nat) (a d : Nat) :
    Dominates A a (a+d) (peak A a d) := by
  induction d with
  | zero =>
    simp only [peak, Nat.add_zero]
    exact ⟨by omega, by omega, fun k l r => by rw [show k = a by omega]; omega,
      fun k l r => by omega⟩
  | succ d ih =>
    obtain ⟨l,r,w,s⟩ := ih
    rw [peak]
    dsimp only
    split
    · refine ⟨by omega, by omega, fun k hk h => ?_, fun k hk h => by omega⟩
      by_cases e : k = a+d+1
      · subst k; omega
      · have := w k hk (by omega)
        omega
    · refine ⟨l, by omega, fun k hk h => ?_, fun k hk h => ?_⟩
      · by_cases e : k = a+d+1
        · subst k; omega
        · exact w k hk (by omega)
      · by_cases e : k = a+d+1
        · subst k; omega
        · exact s k hk (by omega)
#assert_std_axioms peak_spec

theorem Dominates.unique (u : Dominates A a b i) (v : Dominates A a b j) : i = j := by
  have := u.weak j v.lo v.hi
  have := v.weak i u.lo u.hi
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := u.strict j h v.hi; omega
  · exact h
  · have := v.strict i h u.hi; omega
#assert_std_axioms Dominates.unique

def argMax (A : Array Nat) (a b : Nat) := peak A a (b-a)

theorem argMax_spec (A : Array Nat) (h : a ≤ b) : Dominates A a b (argMax A a b) := by
  simpa only [argMax, Nat.add_sub_of_le h] using peak_spec A a (b-a)

def spanMax (f : Fin n → Nat) (s : Simplex n 1) : Nat :=
  val (Array.ofFn f) (argMax (Array.ofFn f) (s.v 0) (s.v 1))

theorem spanMax_le (f : Fin n → Nat) (s : Simplex n 1) (p : Nat) :
    spanMax f s ≤ p ↔ ∀ k, (s.v 0).val ≤ k → k ≤ (s.v 1).val → val (Array.ofFn f) k ≤ p := by
  have d := argMax_spec (Array.ofFn f) (show (s.v 0).val ≤ (s.v 1).val from s.mono _ _ (by decide))
  exact ⟨fun h k l r => Nat.le_trans (d.weak k l r) h, fun h => h _ d.lo d.hi⟩
#assert_std_axioms spanMax_le

/-- The middle face is the tropical product of the two consecutive edges. -/
theorem tropical_2_cocycle (f : Fin n → Nat) (t : Simplex n 2) :
    spanMax f (face 1 t) = Nat.max (spanMax f (face 2 t)) (spanMax f (face 0 t)) := by
  have l : (t.v 0).val ≤ (t.v 1).val := t.mono _ _ (by decide)
  have r : (t.v 1).val ≤ (t.v 2).val := t.mono _ _ (by decide)
  have eq (p : Nat) : spanMax f (face 1 t) ≤ p ↔
      max (spanMax f (face 2 t)) (spanMax f (face 0 t)) ≤ p := by
    rw [Nat.max_le, spanMax_le, spanMax_le, spanMax_le]
    change (∀ k, (t.v 0).val ≤ k → k ≤ (t.v 2).val → _) ↔
      (∀ k, (t.v 0).val ≤ k → k ≤ (t.v 1).val → _) ∧
      (∀ k, (t.v 1).val ≤ k → k ≤ (t.v 2).val → _)
    exact ⟨fun h => ⟨fun k x y => h k x (by omega), fun k x y => h k (by omega) y⟩,
      fun ⟨u,v⟩ k x y => if z : k ≤ (t.v 1).val then u k x z else v k (by omega) y⟩
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))
#assert_std_axioms tropical_2_cocycle

/-! ## Previous strictly greater element -/

structure LeftBound (A : Array Nat) (i a : Nat) : Prop where
  le : a ≤ i
  inside : ∀ k, a ≤ k → k ≤ i → val A k ≤ val A i
  barrier : 0 < a → val A i < val A (a-1)

theorem LeftBound.iff (h : LeftBound A i a) (_hj : j ≤ i) :
    a ≤ j ↔ ∀ k, j ≤ k → k ≤ i → val A k ≤ val A i := by
  refine ⟨fun e k l r => h.inside k (by omega) r, fun f => ?_⟩
  have := h.le
  by_cases e : a ≤ j
  · exact e
  have := h.barrier (by omega)
  have := f (a-1) (by omega) (by omega)
  omega
#assert_std_axioms LeftBound.iff

private def base : List Nat → Nat
  | [] => 0
  | j::_ => j+1

/-- Each stack entry remembers the maximal suffix it absorbed at insertion. -/
private inductive Chain (A : Array Nat) : List Nat → Prop
  | nil : Chain A []
  | push {i s} : LeftBound A i (base s) → Chain A s → Chain A (i::s)

def popLE (A : Array Nat) (x : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | j :: s =>
    if val A j ≤ x then
      let (t, c) := popLE A x s
      (t, c+1)
    else (j::s, 0)

private theorem pop_spec (A : Array Nat) (i : Nat) (s : List Nat) (h : Chain A s) :
    let r := popLE A (val A i) s
    Chain A r.1 ∧ r.2 + r.1.length = s.length ∧ base r.1 ≤ base s ∧
    (∀ k, base r.1 ≤ k → k < base s → val A k ≤ val A i) ∧
    (0 < base r.1 → val A i < val A (base r.1 - 1)) := by
  induction h with
  | nil => simp [popLE, Chain.nil, base]
  | @push j s b c ih =>
    simp only [popLE]
    split
    · obtain ⟨ch, e, le, w, z⟩ := ih
      have := b.le
      simp only [List.length_cons, show base (j::s) = j+1 from rfl]
      refine ⟨ch, by omega, by omega, fun k l r => ?_, z⟩
      by_cases u : k < base s
      · exact w k l u
      have := b.inside k (by omega) (by omega)
      omega
    · dsimp only
      exact ⟨.push b c, by simp, Nat.le_refl _, fun _ l r => by omega,
        fun _ => by simp only [base, Nat.add_sub_cancel]; omega⟩

structure Scan where
  stack : List Nat
  out : Array Nat
  ops : Nat

def sweep (A : Array Nat) : Nat → Scan
  | 0 => ⟨[], #[], 0⟩
  | i+1 =>
    let prev := sweep A i
    let (s, c) := popLE A (val A i) prev.stack
    ⟨i::s, prev.out.push (base s), prev.ops+c+1⟩

private theorem sweep_spec (A : Array Nat) (n : Nat) :
    let r := sweep A n
    Chain A r.stack ∧ base r.stack = n ∧ r.ops + r.stack.length = 2*n ∧
    r.out.size = n ∧ ∀ i, i < n → LeftBound A i (val r.out i) := by
  induction n with
  | zero => simp [sweep, Chain.nil, base]
  | succ n ih =>
    obtain ⟨ch, e, cost, sz, good⟩ := ih
    obtain ⟨ch', c, le, w, z⟩ := pop_spec A n _ ch
    have b : LeftBound A n (base (popLE A (val A n) (sweep A n).stack).1) := by
      refine ⟨by omega, fun k l r => ?_, z⟩
      by_cases h : k = n
      · subst k; omega
      exact w k l (by omega)
    rw [sweep]
    simp only [List.length_cons, Array.size_push]
    refine ⟨.push b ch', rfl, by omega, by omega, fun i hi => ?_⟩
    by_cases h : i < n
    · simpa only [val, Array.getElem?_push, sz, Nat.ne_of_lt h, ↓reduceIte] using good i h
    · have eq : i = n := by omega
      subst i
      simpa only [val, Array.getElem?_push, sz, ↓reduceIte, Option.getD_some] using b

def monotoneLeftBound (A : Array Nat) := (sweep A A.size).out

theorem stack_spec (A : Array Nat) :
    (monotoneLeftBound A).size = A.size ∧
    ∀ i, i < A.size → LeftBound A i (val (monotoneLeftBound A) i) :=
  (sweep_spec A A.size).2.2.2
#assert_std_axioms stack_spec

theorem stack_operations (A : Array Nat) :
    (sweep A A.size).ops + (sweep A A.size).stack.length = 2*A.size ∧
    (sweep A A.size).ops ≤ 2*A.size := by
  have := (sweep_spec A A.size).2.2.1
  exact ⟨this, by omega⟩
#assert_std_axioms stack_operations

/-! ## Local equations and the two outside barriers -/

structure Box (A : Array Nat) (i a b : Nat) : Prop extends Dominates A a b i where
  bounded : b < A.size
  prev : 0 < a → val A i < val A (a-1)
  next : b+1 < A.size → val A i ≤ val A (b+1)

theorem Box.left (h : Box A i a b) : LeftBound A i a :=
  ⟨h.lo, fun k x y => h.weak k x (Nat.le_trans y h.hi), h.prev⟩

private theorem Box.right_le {c d : Nat} (h : Box A i a b) (g : Box A i c d) : b ≤ d := by
  by_cases e : b ≤ d
  · exact e
  have := h.bounded
  have := g.hi
  have := h.strict (d+1) (by omega) (by omega)
  have := g.next (by omega)
  omega

theorem Box.unique {c d : Nat} (h : Box A i a b) (g : Box A i c d) : a = c ∧ b = d :=
  ⟨Nat.le_antisymm ((h.left.iff g.lo).mpr g.left.inside)
    ((g.left.iff h.lo).mpr h.left.inside), Nat.le_antisymm (h.right_le g) (g.right_le h)⟩
#assert_std_axioms Box.unique

private def seek (A : Array Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | d+1 =>
    let j := seek A i d
    if j = i+d ∧ val A (j+1) < val A i then j+1 else j

private theorem seek_spec (A : Array Nat) (i d : Nat) :
    let j := seek A i d
    i ≤ j ∧ j ≤ i+d ∧ (∀ k, i < k → k ≤ j → val A k < val A i) ∧
    (j < i+d → val A i ≤ val A (j+1)) := by
  induction d with
  | zero => simp [seek]; omega
  | succ d ih =>
    obtain ⟨l,r,s,z⟩ := ih
    rw [seek]
    dsimp only
    split
    · rename_i e
      refine ⟨by omega, by omega, fun k h k' => ?_, fun h => by omega⟩
      by_cases t : k = seek A i d + 1
      · exact t.symm ▸ e.2
      exact s k h (by omega)
    · exact ⟨l, by omega, s, fun _ => by omega⟩

@[ext] structure CartesianSpine (A : Array Nat) where
  root : Option Nat
  leftChild : Array (Option Nat)
  rightChild : Array (Option Nat)
  L : Array Nat
  R : Array Nat

namespace CartesianSpine

variable {T : CartesianSpine A}

def lo (T : CartesianSpine A) := val T.L
def hi (T : CartesianSpine A) := val T.R
def lc (T : CartesianSpine A) (i : Nat) := T.leftChild[i]?.getD none
def rc (T : CartesianSpine A) (i : Nat) := T.rightChild[i]?.getD none

abbrev Node (T : CartesianSpine A) (o : Option Nat) (a b : Nat) : Prop :=
  o = some (o.getD 0) ∧ o.getD 0 < A.size ∧ T.lo (o.getD 0) = a ∧ T.hi (o.getD 0) = b

abbrev Row (T : CartesianSpine A) (i : Nat) : Prop :=
  T.lo i ≤ i ∧ i ≤ T.hi i ∧ T.hi i < A.size ∧
  (if T.lo i < i then T.Node (T.lc i) (T.lo i) (i-1) ∧ val A ((T.lc i).getD 0) ≤ val A i
   else T.lc i = none) ∧
  (if i < T.hi i then T.Node (T.rc i) (i+1) (T.hi i) ∧ val A ((T.rc i).getD 0) < val A i
   else T.rc i = none)

abbrev Header (T : CartesianSpine A) : Prop :=
  T.L.size = A.size ∧ T.R.size = A.size ∧ T.leftChild.size = A.size ∧
  T.rightChild.size = A.size ∧
  (if A.size = 0 then T.root = none else T.Node T.root 0 (A.size-1))

def check (T : CartesianSpine A) : Bool :=
  decide T.Header && (List.range A.size).all fun i => decide (T.Row i)

theorem check_iff : T.check = true ↔ T.Header ∧ ∀ i, i < A.size → T.Row i := by
  simp [check, List.all_eq_true]
#assert_std_axioms check_iff

private theorem subtree (h : T.check = true) (d : Nat) (i : Nat) (e : i < A.size)
    (len : T.hi i - T.lo i < d) :
    Dominates A (T.lo i) (T.hi i) i ∧
    ((0 < T.lo i → val A i < val A (T.lo i - 1)) →
     (T.hi i+1 < A.size → val A i ≤ val A (T.hi i+1)) →
     ∀ k, T.lo i ≤ k → k ≤ T.hi i → Box A k (T.lo k) (T.hi k)) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    obtain ⟨l,r,bound,cl,cr⟩ := (check_iff.mp h).2 i e
    have left (p : T.lo i < i) := by
      rw [ite_eq_left p] at cl
      obtain ⟨⟨_,hi,x,y⟩,u⟩ := cl
      have recL := ih _ hi (by omega)
      rw [x,y] at recL
      exact And.intro u recL
    have right (p : i < T.hi i) := by
      rw [ite_eq_left p] at cr
      obtain ⟨⟨_,hi,x,y⟩,u⟩ := cr
      have recR := ih _ hi (by omega)
      rw [x,y] at recR
      exact And.intro u recR
    have strict (k : Nat) (hk : i < k) (kb : k ≤ T.hi i) : val A k < val A i := by
      obtain ⟨u,g,_⟩ := right (by omega)
      exact Nat.lt_of_le_of_lt (g.weak k hk kb) u
    have dm : Dominates A (T.lo i) (T.hi i) i := by
      refine ⟨l,r,fun k hk kb => ?_, strict⟩
      rcases Nat.lt_trichotomy k i with u|u|u
      · obtain ⟨z,g,_⟩ := left (by omega)
        exact Nat.le_trans (g.weak k hk (by omega)) z
      · subst k; omega
      · exact Nat.le_of_lt (strict k u kb)
    refine ⟨dm, fun prev next k hk kb => ?_⟩
    rcases Nat.lt_trichotomy k i with u|u|u
    · obtain ⟨z,_,g⟩ := left (by omega)
      exact g (fun h => Nat.lt_of_le_of_lt z (prev h))
        (fun _ => by rw [show i-1+1 = i by omega]; exact z) k hk (by omega)
    · subst k; exact ⟨dm,bound,prev,next⟩
    · obtain ⟨z,_,g⟩ := right (by omega)
      exact g (fun _ => z) (fun h => Nat.le_trans (Nat.le_of_lt z) (next h)) k u kb

theorem box (h : T.check = true) (e : i < A.size) : Box A i (T.lo i) (T.hi i) := by
  have u := (check_iff.mp h).1.2.2.2.2
  rw [ite_eq_right (by omega)] at u
  obtain ⟨_,r,x,y⟩ := u
  have g := (subtree h A.size _ r (by omega)).2
  rw [x,y] at g
  exact g (fun _ => by omega) (fun _ => by omega) i (by omega) (by omega)
#assert_std_axioms box

theorem interval_dominance (h : T.check = true) (e : i < A.size) (hj : j ≤ i) :
    T.lo i ≤ j ↔ ∀ k, j ≤ k → k ≤ i → val A k ≤ val A i :=
  (box h e).left.iff hj
#assert_std_axioms interval_dominance

private def rightEnd (A : Array Nat) (i : Nat) := seek A i (A.size-1-i)

/-- Deterministic construction using interval queries. The checker only reads
the resulting arrays. The parity algorithm needs just the left endpoints. -/
def build (A : Array Nat) : CartesianSpine A :=
  let l := monotoneLeftBound A
  ⟨if A.size = 0 then none else some (argMax A 0 (A.size-1)),
   Array.ofFn fun i : Fin A.size =>
     if val l i < i.val then some (argMax A (val l i) (i.val-1)) else none,
   Array.ofFn fun i : Fin A.size =>
     if i.val < rightEnd A i then some (argMax A (i.val+1) (rightEnd A i)) else none,
   l, Array.ofFn fun i : Fin A.size => rightEnd A i⟩

private theorem build_box (e : i < A.size) : Box A i ((build A).lo i) ((build A).hi i) := by
  have x : (build A).hi i = seek A i (A.size-1-i) := by
    simp [hi, val, build, e, rightEnd]
  rw [x]
  have u : LeftBound A i ((build A).lo i) := (stack_spec A).2 i e
  obtain ⟨l,r,s,z⟩ := seek_spec A i (A.size-1-i)
  refine ⟨⟨u.le,l,fun k hk kb => ?_,s⟩,by omega,u.barrier,fun h => z (by omega)⟩
  by_cases g : k ≤ i
  · exact u.inside k hk g
  exact Nat.le_of_lt (s k (by omega) kb)

private theorem build_node (h : a ≤ b) (hb : b < A.size)
    (p : 0 < a → val A (argMax A a b) < val A (a-1))
    (q : b+1 < A.size → val A (argMax A a b) ≤ val A (b+1)) :
    (build A).Node (some (argMax A a b)) a b := by
  have d := argMax_spec A h
  have e := Nat.lt_of_le_of_lt d.hi hb
  exact ⟨rfl,e,(build_box e).unique ⟨d,hb,p,q⟩⟩

theorem build_checked (A : Array Nat) : (build A).check = true := by
  apply check_iff.mpr
  constructor
  · refine ⟨(stack_spec A).1, Array.size_ofFn, Array.size_ofFn, Array.size_ofFn, ?_⟩
    split
    · simp [build, *]
    · rename_i h
      rw [show (build A).root = some (argMax A 0 (A.size-1)) by simp [build,h]]
      exact build_node (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
  intro i e
  let t := build A
  have g : Box A i (t.lo i) (t.hi i) := build_box e
  have l := g.lo
  have r := g.hi
  have b := g.bounded
  have xl : t.lc i = (if t.lo i < i then some (argMax A (t.lo i) (i-1)) else none) := by
    simp [lc,t,build,lo,e]
  have xr : t.rc i = (if i < t.hi i then some (argMax A (i+1) (t.hi i)) else none) := by
    simp [rc,t,build,hi,val,e]
  change t.Row i
  refine ⟨l,r,b,?_,?_⟩
  · rw [xl]
    split
    · have p := argMax_spec A (show t.lo i ≤ i-1 by omega)
      have := p.hi
      have z := g.weak _ p.lo (by omega)
      exact ⟨build_node (by omega) (by omega) (fun x => Nat.lt_of_le_of_lt z (g.prev x))
        (fun _ => by rw [show i-1+1 = i by omega]; exact z), z⟩
    · rfl
  · rw [xr]
    split
    · have p := argMax_spec A (show i+1 ≤ t.hi i by omega)
      have z := g.strict _ p.lo p.hi
      exact ⟨build_node (by omega) b (fun _ => z)
        (fun x => Nat.le_trans (Nat.le_of_lt z) (g.next x)), z⟩
    · rfl
#assert_std_axioms build_checked

private theorem node_eq (h : T.check = true) {o : Option Nat} (g : T.Node o a b) :
    o = some (argMax A a b) := by
  obtain ⟨eq,e,x,y⟩ := g
  have d := (box h e).toDominates
  rw [x,y] at d
  exact eq.trans (congrArg some (d.unique (argMax_spec A (Nat.le_trans d.lo d.hi))))

private theorem children (h : T.check = true) (e : i < A.size) :
    T.lc i = (if T.lo i < i then some (argMax A (T.lo i) (i-1)) else none) ∧
    T.rc i = (if i < T.hi i then some (argMax A (i+1) (T.hi i)) else none) := by
  obtain ⟨_,_,_,l,r⟩ := (check_iff.mp h).2 i e
  constructor
  · split
    · rw [ite_eq_left (by assumption)] at l; exact node_eq h l.1
    · rw [ite_eq_right (by assumption)] at l; exact l
  · split
    · rw [ite_eq_left (by assumption)] at r; exact node_eq h r.1
    · rw [ite_eq_right (by assumption)] at r; exact r

private theorem arr_eq {α : Type} {xs ys : Array α} {d : α} (x : xs.size = n) (y : ys.size = n)
    (g : ∀ i, i < n → xs[i]?.getD d = ys[i]?.getD d) : xs = ys := by
  apply Array.ext (x.trans y.symm)
  intro i h k
  simpa only [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem k, Option.getD_some]
    using g i (by omega)

theorem unique {U : CartesianSpine A} (h : T.check = true) (g : U.check = true) : T = U := by
  obtain ⟨a₁,b₁,c₁,d₁,r₁⟩ := (check_iff.mp h).1
  obtain ⟨a₂,b₂,c₂,d₂,r₂⟩ := (check_iff.mp g).1
  have eq (i : Nat) (e : i < A.size) := (box h e).unique (box g e)
  apply CartesianSpine.ext
  · by_cases z : A.size = 0
    · rw [ite_eq_left z] at r₁ r₂
      exact r₁.trans r₂.symm
    rw [ite_eq_right z] at r₁ r₂
    exact (node_eq h r₁).trans (node_eq g r₂).symm
  · apply arr_eq (d := none) c₁ c₂
    intro i e
    change T.lc i = U.lc i
    rw [(children h e).1, (children g e).1, (eq i e).1]
  · apply arr_eq (d := none) d₁ d₂
    intro i e
    change T.rc i = U.rc i
    rw [(children h e).2, (children g e).2, (eq i e).2]
  · exact arr_eq (d := 0) a₁ a₂ (fun i e => (eq i e).1)
  · exact arr_eq (d := 0) b₁ b₂ (fun i e => (eq i e).2)
#assert_std_axioms unique

theorem monotoneLeftBound_eq (h : T.check = true) : monotoneLeftBound A = T.L :=
  congrArg CartesianSpine.L (unique (build_checked A) h)
#assert_std_axioms monotoneLeftBound_eq

/-- Allowing a tie on the right permits the first of two equal maxima
to be the root. Its right child has an incorrect left boundary. -/
#tooth right_tie :
    let A := #[4,4]
    let T : CartesianSpine A := ⟨some 0, #[none,none], #[some 1,none], #[0,1], #[1,1]⟩
    T.Header ∧ T.Row 1 ∧ T.Node (T.rc 0) 1 1 ∧ val A 1 ≤ val A 0 ∧
    T.check = false ∧ 0 < T.lo 1 ∧ (∀ k, k ≤ 1 → val A k ≤ val A 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro k hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl|rfl <;> decide
#assert_std_axioms right_tie

end CartesianSpine
end Dsig.Logic.SimplicialNerveCocycle
