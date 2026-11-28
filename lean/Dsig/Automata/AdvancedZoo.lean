import Dsig.Tooth

/-! Finite run certificates and semiring evaluation of finite branching automata. -/
namespace Dsig.Automata

attribute [local instance high] instBEqOfDecidableEq

structure Nfa (Sym : Type) (n : Nat) where
  init : Fin n → Bool
  accept : Fin n → Bool
  edge : Fin n → Sym → Fin n → Bool

inductive AcceptsFrom (a : Nfa Sym n) : Fin n → List Sym → Prop where
  | done : a.accept q = true → AcceptsFrom a q []
  | step : a.edge q x r = true → AcceptsFrom a r w → AcceptsFrom a q (x :: w)

def Nfa.Lang (a : Nfa Sym n) (w : List Sym) := ∃ q, a.init q = true ∧ AcceptsFrom a q w

private def pathFrom (a : Nfa Sym n) (q : Fin n) : List Sym → List (Fin n) → Bool
  | [], [] => a.accept q
  | x :: xs, r :: rs => a.edge q x r && pathFrom a r xs rs
  | _, _ => false

def checkNfaPath (a : Nfa Sym n) (w : List Sym) : List (Fin n) → Bool
  | [] => false
  | q :: qs => a.init q && pathFrom a q w qs

theorem checkNfaPath_sound (h : checkNfaPath a w path = true) : a.Lang w := by
  cases path with
  | nil => contradiction
  | cons q qs =>
    obtain ⟨hi, hp⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨q, hi, ?_⟩
    clear hi h
    induction w generalizing q qs with
    | nil => cases qs with
             | nil => exact .done hp
             | cons => contradiction
    | cons x w ih =>
      cases qs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp hp
        exact .step he (ih r rs hs)

/-- The characteristic function of a state set. -/
abbrev Mask (n : Nat) := Fin n → Bool

def stepSet (a : Nfa Sym n) (s : Mask n) (x : Sym) (r : Fin n) : Bool :=
  (List.finRange n).any fun q => s q && a.edge q x r

private def covers (s t : Mask n) : Bool := decide (∀ q, s q = true → t q = true)

private def subsetRows (a : Nfa Sym n) (link : Mask n → Mask n → Bool) (s : Mask n) :
    List Sym → List (Mask n) → Bool
  | [], [] => decide (∀ q, s q = true → a.accept q = false)
  | x :: xs, t :: ts => link (stepSet a s x) t && subsetRows a link t xs ts
  | _, _ => false

private def checkMasks (a : Nfa Sym n) (w : List Sym) (s : Mask n) (rows : List (Mask n)) :=
  covers a.init s && subsetRows a covers s w rows

private theorem masks_absent (h : checkMasks a w s rows = true) : ¬ a.Lang w := by
  rintro ⟨q,hi,path⟩
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp h
  have hq := (of_decide_eq_true hc) q hi
  clear h hi hc
  induction path generalizing s rows with
  | done hf =>
    cases rows with
    | nil => exact Bool.noConfusion (hf.symm.trans ((of_decide_eq_true hr) _ hq))
    | cons => contradiction
  | @step q x r w he _ ih =>
    cases rows with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hr
      apply ih ht
      apply (of_decide_eq_true hl) r
      exact List.any_eq_true.mpr ⟨q, List.mem_finRange _, by simp [hq,he]⟩

private def unpack (row : BitVec n) : Mask n := fun q => row.getLsbD q.val

/-- Each certificate row has exactly n state bits. Transition closure ranges
over the source and destination states of this input letter. -/
def checkNfaUpperSubset (a : Nfa Sym n) (w : List Sym) (start : BitVec n) (rows : List (BitVec n)) :=
  checkMasks a w (unpack start) (rows.map unpack)

theorem nfaUpperSubset_implies_absent (h : checkNfaUpperSubset a w start rows = true) : ¬ a.Lang w :=
  masks_absent h

#guard
  let a : Nfa Unit 3 := ⟨fun q => q == 0, fun q => q == 2, fun q _ r => q == r⟩
  checkNfaUpperSubset a [()] 1#3 [3#3]

#tooth tooth_nfa_underclosed_subset_forges_absence :
    let a : Nfa Unit 1 := ⟨fun _ => true, fun _ => true, fun _ _ _ => true⟩
    let noStates : Mask 1 := fun _ => false
    a.Lang [()] ∧ subsetRows a (fun t u => covers u t) a.init [()] [noStates] = true ∧
      checkNfaUpperSubset a [()] 1#1 [0#1] = false :=
  ⟨checkNfaPath_sound (path := [0,0]) (by decide), by decide, by decide⟩

#tooth tooth_missing_nfa_edge_rejected :
    let a : Nfa Unit 2 := ⟨fun q => q == 0, fun q => q == 1, fun _ _ _ => false⟩
    checkNfaPath a [()] [0,1] = false := by decide

/-! ## Data words

The operational history is a decreasing list of all distinct data seen. A
strict maximum is checked at its head. The gap scan stops at the first smaller
entry, so its preceding entry (when present) is a strict upper neighbor.
The language semantics below keeps the original, unsorted event history. -/

inductive Guard (k : Nat) where
  | any
  | equal (r : Fin k)
  | localFresh
  | globalMax
  | globalGap
  deriving DecidableEq, Repr

structure Move (k : Nat) where
  target : Nat
  guard : Guard k
  write : Option (Fin k)
  deriving DecidableEq, Repr

structure RegAut (Sym : Type) (k : Nat) where
  initial : Nat
  final : Nat → Bool
  moves : Nat → Sym → List (Move k)

abbrev Registers (k : Nat) := Fin k → Option Nat

private def update (rs : Registers k) (dst : Option (Fin k)) (d : Nat) : Registers k :=
  fun r => if some r = dst then some d else rs r

private def insertSeen (d : Nat) : List Nat → List Nat
  | [] => [d]
  | x :: xs => if d > x then d :: x :: xs else if d = x then x :: xs else x :: insertSeen d xs

private theorem insert_mem : ∀ xs : List Nat, v ∈ insertSeen d xs ↔ v = d ∨ v ∈ xs := by
  intro xs
  induction xs with
  | nil => simp [insertSeen]
  | cons x xs ih =>
    unfold insertSeen
    split
    · simp
    · split
      · rename_i he; subst d; simp
      · simp only [List.mem_cons, ih]; exact or_left_comm

private theorem insert_sorted {xs : List Nat} (hs : xs.Pairwise (· > ·)) :
    (insertSeen d xs).Pairwise (· > ·) := by
  induction xs with
  | nil => simp [insertSeen]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    unfold insertSeen
    split
    · rename_i h
      exact List.pairwise_cons.mpr ⟨by
        intro v hv; rcases List.mem_cons.mp hv with rfl | hv
        exact h
        exact Nat.lt_trans (hx v hv) h, hs⟩
    · split
      · exact hs
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ih ht⟩
        intro v hv
        rcases (insert_mem _).mp hv with rfl | hv
        · omega
        · exact hx v hv

private def freshGap (d : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if x < d then true else if x = d then false else freshGap d xs

private theorem freshGap_iff (hs : xs.Pairwise (· > ·)) : freshGap d xs = true ↔ d ∉ xs := by
  induction xs with
  | nil => simp [freshGap]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    by_cases h : x < d
    · have hn : d ∉ xs := fun hm => Nat.lt_asymm h (hx d hm)
      simp [freshGap,h,hn, Nat.ne_of_gt h]
    · by_cases he : x = d
      · subst x; simp [freshGap]
      · simp [freshGap, h, he, Ne.symm he, ih ht]

private def okGuard (rs : Registers k) (seen : List Nat) (d : Nat) : Guard k → Bool
  | .any => true
  | .equal r => decide (rs r = some d)
  | .localFresh => decide (∀ r, rs r ≠ some d)
  | .globalMax => seen.head?.all (· < d)
  | .globalGap => freshGap d seen

def Guard.Allows (rs : Registers k) (history : List Nat) (d : Nat) : Guard k → Prop
  | .any => True
  | .equal r => rs r = some d
  | .localFresh => ∀ r, rs r ≠ some d
  | .globalMax => ∀ x ∈ history, x < d
  | .globalGap => d ∉ history

private theorem guard_sound (hs : seen.Pairwise (· > ·)) (mem : ∀ x, x ∈ hist ↔ x ∈ seen)
    (h : okGuard rs seen d g = true) : Guard.Allows rs hist d g := by
  cases g with
  | any => trivial
  | equal r => exact (of_decide_eq_true h : rs r = some d)
  | localFresh => exact (of_decide_eq_true h : ∀ r, rs r ≠ some d)
  | globalGap => exact fun hm => (freshGap_iff hs).mp h ((mem _).mp hm)
  | globalMax =>
    intro x hx
    have hm := (mem _).mp hx
    cases seen with
    | nil => contradiction
    | cons y ys =>
      have hy : y < d := of_decide_eq_true h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hy
      · exact Nat.lt_trans ((List.pairwise_cons.mp hs).1 _ hm) hy

inductive RegRun (a : RegAut Sym k) : Nat → Registers k → List Nat → List (Sym × Nat) → Prop where
  | done : a.final q = true → RegRun a q rs hist []
  | step : m ∈ a.moves q c → Guard.Allows rs hist d m.guard →
      RegRun a m.target (update rs m.write d) (d :: hist) word →
      RegRun a q rs hist ((c,d) :: word)

private def regRows (a : RegAut Sym k) (q : Nat) (rs : Registers k) (seen : List Nat) :
    List (Sym × Nat) → List (Move k) → Bool
  | [], [] => a.final q
  | (c,d) :: w, m :: ms => decide (m ∈ a.moves q c) && okGuard rs seen d m.guard &&
    regRows a m.target (update rs m.write d) (insertSeen d seen) w ms
  | _, _ => false

def checkRegAutRun (a : RegAut Sym k) := regRows a a.initial (fun _ => none) []

theorem checkRegAutRun_sound (ok : checkRegAutRun a w trace = true) :
    RegRun a a.initial (fun _ => none) [] w := by
  have go (w : List _) (ms : List _) (q : Nat) (rs : Registers _) (seen hist : List Nat)
      (hs : seen.Pairwise (· > ·)) (mem : ∀ v, v ∈ hist ↔ v ∈ seen)
      (h : regRows a q rs seen w ms = true) : RegRun a q rs hist w := by
    induction w generalizing ms q rs seen hist with
    | nil => cases ms with
             | nil => exact .done h
             | cons => contradiction
    | cons sym w ih =>
      obtain ⟨c,d⟩ := sym
      cases ms with
      | nil => contradiction
      | cons m ms =>
        simp only [regRows, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .step h.1.1 (guard_sound hs mem h.1.2)
          (ih _ _ _ _ _ (insert_sorted hs) (by intro v; simp only [insert_mem, List.mem_cons, mem]) h.2)
  exact go _ _ _ _ _ _ .nil (fun _ => Iff.rfl) ok

private def session : RegAut Unit 1 :=
  ⟨0, fun _ => true, fun _ _ => [⟨0,.globalGap,some 0⟩, ⟨0,.localFresh,some 0⟩]⟩

#tooth tooth_stale_session_reused_rejected :
    let g : Move 1 := ⟨0,.globalGap,some 0⟩
    let l : Move 1 := ⟨0,.localFresh,some 0⟩
    let w := [((),3),((),9),((),3)]
    checkRegAutRun session w [g,g,l] = true ∧ checkRegAutRun session w [g,g,g] = false := by decide

#guard checkRegAutRun session [((),9),((),3),((),6)] (List.replicate 3 ⟨0,.globalGap,some 0⟩)

#guard
  let a : RegAut Unit 1 := ⟨0, fun _ => true, fun _ _ => [⟨0,.globalMax,some 0⟩]⟩
  let witness := List.replicate 2 ⟨0,.globalMax,some 0⟩
  checkRegAutRun a [((),0),((),1)] witness && !checkRegAutRun a [((),7),((),5)] witness

/-! ## Subsequential transducers -/

structure Subseq (Q A B : Type) where
  initial : Q
  transition : Q → A → Option (Q × List B)
  finish : Q → Option (List B)

inductive Emits (t : Subseq Q A B) : Q → List A → List B → Prop where
  | stop : t.finish q = some out → Emits t q [] out
  | take : t.transition q a = some (r, chunk) → Emits t r w out →
      Emits t q (a :: w) (chunk ++ out)

def transduce (t : Subseq Q A B) (q : Q) : List A → Option (List B)
  | [] => t.finish q
  | a :: w => do
    let (r,chunk) ← t.transition q a
    return chunk ++ (← transduce t r w)

theorem emits_eval (h : Emits t q w out) : transduce t q w = some out := by
  induction h with
  | stop hf => exact hf
  | take he _ ih => simp [transduce, he, ih]

theorem subsequential_determinism (h : Emits t q w u) (h' : Emits t q w v) : u = v :=
  Option.some.inj ((emits_eval h).symm.trans (emits_eval h'))

/-! ## Semiring weights

Addition combines alternatives. Multiplication in transition order composes
a path. Neither commutativity of multiplication nor idempotence is needed. -/

structure Semiring (S : Type) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  addAssoc : ∀ x y z, add (add x y) z = add x (add y z)
  addComm : ∀ x y, add x y = add y x
  zeroAdd : ∀ x, add zero x = x
  mulAssoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  oneMul : ∀ x, mul one x = x
  mulOne : ∀ x, mul x one = x
  zeroMul : ∀ x, mul zero x = zero
  mulZero : ∀ x, mul x zero = zero
  leftDistrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  rightDistrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

structure SemiringHom (s : Semiring S) (t : Semiring T) where
  map : S → T
  zero : map s.zero = t.zero
  one : map s.one = t.one
  add : ∀ x y, map (s.add x y) = t.add (map x) (map y)
  mul : ∀ x y, map (s.mul x y) = t.mul (map x) (map y)

structure Weighted (Q A S : Type) where
  trans : Q → A → List (Q × S)
  final : Q → S

def Weighted.map (φ : S → T) (a : Weighted Q A S) : Weighted Q A T :=
  ⟨fun q x => (a.trans q x).map (fun (r,w) => (r,φ w)), fun q => φ (a.final q)⟩

def weight (s : Semiring S) (a : Weighted Q A S) (q : Q) : List A → S
  | [] => a.final q
  | x :: w => (a.trans q x).foldr (fun (r,v) z => s.add (s.mul v (weight s a r w)) z) s.zero

theorem semiringHom_preserves_weight {s : Semiring S} {t : Semiring T} (φ : SemiringHom s t) (a : Weighted Q A S) (q : Q) (w : List A) :
    φ.map (weight s a q w) = weight t (a.map φ.map) q w := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih =>
    simp only [weight, Weighted.map, List.foldr_map]
    induction a.trans q x with
    | nil => exact φ.zero
    | cons edge es tail =>
      rcases edge with ⟨r,v⟩
      simp only [List.foldr_cons, φ.add, φ.mul, ih, tail, Weighted.map]

def natural : Semiring Nat :=
  ⟨0,1,(·+·),(·*·),Nat.add_assoc,Nat.add_comm,Nat.zero_add,Nat.mul_assoc,Nat.one_mul,
   Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.mul_add,Nat.add_mul⟩

def boolean : Semiring Bool :=
  ⟨false,true,(·||·),(·&&·),by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩

def support : SemiringHom natural boolean where
  map n := decide (n ≠ 0)
  zero := rfl
  one := rfl
  add x y := by cases x <;> cases y <;> simp [natural, boolean]
  mul x y := by cases x <;> cases y <;> simp [natural, boolean]

/-- Infinite cost is represented by none. -/
private def cheapest : Option Nat → Option Nat → Option Nat
  | none,b => b
  | a,none => a
  | some a,some b => some (min a b)

private def costPlus : Option Nat → Option Nat → Option Nat
  | some a,some b => some (a+b)
  | _,_ => none

def tropical : Semiring (Option Nat) where
  zero := none
  one := some 0
  add := cheapest
  mul := costPlus
  addAssoc := by intro x y z; cases x <;> cases y <;> cases z <;> simp [cheapest] <;> omega
  addComm := by intro x y; cases x <;> cases y <;> simp [cheapest] <;> omega
  zeroAdd := by intro x; rfl
  mulAssoc := by intro x y z; cases x <;> cases y <;> cases z <;> simp [costPlus, Nat.add_assoc]
  oneMul := by intro x; cases x <;> simp [costPlus]
  mulOne := by intro x; cases x <;> simp [costPlus]
  zeroMul := by intro x; rfl
  mulZero := by intro x; cases x <;> rfl
  leftDistrib := by intro x y z; cases x <;> cases y <;> cases z <;> simp [costPlus, cheapest] <;> omega
  rightDistrib := by intro x y z; cases x <;> cases y <;> cases z <;> simp [costPlus, cheapest] <;> omega

/-- An edge list retains parallel transitions as separate choices. -/
structure Branches (Q A : Type) where
  next : Q → A → List Q
  accept : Q → Bool

def Branches.counting (a : Branches Q A) : Weighted Q A Nat :=
  ⟨fun q x => (a.next q x).map (·,1), fun q => if a.accept q then 1 else 0⟩

def Branches.paths (a : Branches Q A) (q : Q) : List A → List (List Q)
  | [] => if a.accept q then [[q]] else []
  | x :: w => (a.next q x).flatMap fun r => (a.paths r w).map (q :: ·)

theorem count_eq_path_count (a : Branches Q A) (q : Q) (w : List A) :
    weight natural a.counting q w = (a.paths q w).length := by
  induction w generalizing q with
  | nil => simp [weight, Branches.counting, Branches.paths]; split <;> rfl
  | cons x w ih =>
    simp only [weight, Branches.counting, Branches.paths, List.foldr_map]
    induction a.next q x with
    | nil => rfl
    | cons r rs tail => simp_all [natural, Branches.counting]

theorem count_zero_iff_no_paths (a : Branches Q A) :
    weight natural a.counting q w = 0 ↔ a.paths q w = [] := by
  rw [count_eq_path_count, List.length_eq_zero_iff]

theorem boolean_match_iff_paths (a : Branches Q A) :
    weight boolean (a.counting.map support.map) q w = true ↔ a.paths q w ≠ [] := by
  rw [← semiringHom_preserves_weight support, count_eq_path_count]
  change decide (_ ≠ 0) = true ↔ _
  rw [decide_eq_true_eq]
  exact not_congr List.length_eq_zero_iff

#guard
  let a : Weighted Unit Unit (Option Nat) :=
    ⟨fun _ _ => [((),some 7),((),none),((),some 3)], fun _ => some 2⟩
  weight tropical a () [(),()] == some 8

#tooth tooth_partial_path_list_undercounts :
    let a : Branches Unit Unit := ⟨fun _ _ => [(),()], fun _ => true⟩
    let partialPaths : List (List Unit) := []
    partialPaths.length = 0 ∧ (∀ path ∈ partialPaths, path ∈ a.paths () [()]) ∧
    weight natural a.counting () [()] = 2 ∧
    weight boolean (a.counting.map support.map) () [()] = true := by decide

end Dsig.Automata
