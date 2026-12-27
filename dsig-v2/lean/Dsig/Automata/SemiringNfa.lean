/-! NFA run/absence certificates, register automata over data words, semiring-weighted
    branching automata, and encoding-aware non-exfiltration soundness. -/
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

theorem falsifier_nfa_underclosed_subset_forges_absence :
    let a : Nfa Unit 1 := ⟨fun _ => true, fun _ => true, fun _ _ _ => true⟩
    let noStates : Mask 1 := fun _ => false
    a.Lang [()] ∧ subsetRows a (fun t u => covers u t) a.init [()] [noStates] = true ∧
      checkNfaUpperSubset a [()] 1#1 [0#1] = false :=
  ⟨checkNfaPath_sound (path := [0,0]) (by decide), by decide, by decide⟩

theorem falsifier_missing_nfa_edge_rejected :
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

theorem falsifier_stale_session_reused_rejected :
    let g : Move 1 := ⟨0,.globalGap,some 0⟩
    let l : Move 1 := ⟨0,.localFresh,some 0⟩
    let w := [((),3),((),9),((),3)]
    checkRegAutRun session w [g,g,l] = true ∧ checkRegAutRun session w [g,g,g] = false := by decide

#guard checkRegAutRun session [((),9),((),3),((),6)] (List.replicate 3 ⟨0,.globalGap,some 0⟩)

#guard
  let a : RegAut Unit 1 := ⟨0, fun _ => true, fun _ _ => [⟨0,.globalMax,some 0⟩]⟩
  let witness := List.replicate 2 ⟨0,.globalMax,some 0⟩
  checkRegAutRun a [((),0),((),1)] witness && !checkRegAutRun a [((),7),((),5)] witness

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

theorem falsifier_partial_path_list_undercounts :
    let a : Branches Unit Unit := ⟨fun _ _ => [(),()], fun _ => true⟩
    let partialPaths : List (List Unit) := []
    partialPaths.length = 0 ∧ (∀ path ∈ partialPaths, path ∈ a.paths () [()]) ∧
    weight natural a.counting () [()] = 2 ∧
    weight boolean (a.counting.map support.map) () [()] = true := by decide

/-! ## Encoding-aware non-exfiltration

Given a guarded secret `s : List UInt8`, we define its canonical leak encodings:
* raw bytes,
* lowercase and uppercase hex,
* 3-phase unpadded Base64 inner slices (all 3 alignment offsets `mod 3`, both standard RFC 4648
  and URL-safe alphabets),
* URL percent-encoded (uppercase and lowercase `%XX`),
* JSON `\u00XX`-escaped (lowercase and uppercase).

`overlappingChunks_cover` proves that overlapping sliding chunks of width `c` and stride `st`
(`1 ≤ st ≤ c`) catch both every full occurrence of any non-empty variant and every split-boundary
slice of length `≥ c + st - 1`. `b64PhaseInner_occurs_in_full_encode` proves that whenever
`s` is embedded inside any surrounding string `pre ++ s ++ suf` and Base64-encoded (standard or
URL-safe), the phase-`(pre.length % 3)` inner slice of `s` occurs verbatim in the encoded output.
`encodingAwareNonExfil_sound` combines overlapping encoded-variant absence with a bound NFA
credential-absence certificate. -/

/-- `needle` occurs as a contiguous sublist of `haystack`. -/
def OccursIn (needle haystack : List UInt8) : Prop :=
  ∃ pre suf : List UInt8, haystack = pre ++ needle ++ suf

theorem occursIn_refl (xs : List UInt8) : OccursIn xs xs :=
  ⟨[], [], by simp⟩

theorem occursIn_trans {a b c : List UInt8} (h1 : OccursIn a b) (h2 : OccursIn b c) :
    OccursIn a c := by
  rcases h1 with ⟨p1, s1, rfl⟩
  rcases h2 with ⟨p2, s2, rfl⟩
  refine ⟨p2 ++ p1, s1 ++ s2, ?_⟩
  simp [List.append_assoc]

theorem occursIn_take_drop (xs : List UInt8) (off len : Nat) :
    OccursIn ((xs.drop off).take len) xs := by
  refine ⟨xs.take off, xs.drop (off + len), ?_⟩
  have h1 : xs = xs.take off ++ xs.drop off := (List.take_append_drop off xs).symm
  have h2 : xs.drop off = (xs.drop off).take len ++ (xs.drop off).drop len :=
    (List.take_append_drop len (xs.drop off)).symm
  rw [List.drop_drop] at h2
  rw [List.append_assoc, ← h2]
  exact h1

/-- Slice `v[off .. off + len)`. -/
def sliceBytes (v : List UInt8) (off len : Nat) : List UInt8 :=
  (v.drop off).take len

private def overlappingOffsetsGo (len c st : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, off =>
    if off + c ≤ len then off :: overlappingOffsetsGo len c st fuel (off + st)
    else []

/-- Overlapping chunk start offsets `0, st, 2*st, ...` with `off + c ≤ len`, plus the tail offset
    `len - c` whenever `c < len`. -/
def overlappingOffsets (c st len : Nat) : List Nat :=
  if len ≤ c then [0]
  else
    let base := overlappingOffsetsGo len c st (len + 1) 0
    if (len - c) ∈ base then base else base ++ [len - c]

/-- Overlapping chunks of `v` of width `c` and stride `st` (or `[v]` when `v.length ≤ c`). -/
def overlappingChunks (c st : Nat) (v : List UInt8) : List (List UInt8) :=
  if v.length ≤ c then [v]
  else (overlappingOffsets c st v.length).map fun off => sliceBytes v off c

private theorem mem_overlappingOffsetsGo_step (len c st : Nat) (hst : 1 ≤ st) :
    ∀ (fuel off k : Nat), k < fuel → off + k * st + c ≤ len →
      off + k * st ∈ overlappingOffsetsGo len c st fuel off
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | fuel + 1, off, 0, _, hle => by
    simp only [Nat.zero_mul, Nat.add_zero] at hle ⊢
    unfold overlappingOffsetsGo
    rw [ite_eq_left hle]
    exact List.mem_cons_self
  | fuel + 1, off, k + 1, hk, hle => by
    have h0 : off + c ≤ len := by
      have : (k + 1) * st ≥ st := Nat.le_mul_of_pos_left st (Nat.succ_pos k)
      omega
    unfold overlappingOffsetsGo
    rw [ite_eq_left h0]
    apply List.mem_cons_of_mem
    have hEq : off + (k + 1) * st = (off + st) + k * st := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hEq] at hle ⊢
    exact mem_overlappingOffsetsGo_step len c st hst fuel (off + st) k (by omega) hle

/-- When `v ≠ []`, any full copy `v` is covered by `overlappingChunks c st v` for any `1 ≤ st ≤ c`. -/
theorem overlappingChunks_cover_full {c st : Nat} (hst : 1 ≤ st) (_hc : st ≤ c)
    {v : List UInt8} (_hne : v ≠ []) :
    ∃ k ∈ overlappingChunks c st v, OccursIn k v := by
  by_cases hShort : v.length ≤ c
  · exact ⟨v, by simp [overlappingChunks, hShort], occursIn_refl v⟩
  · have hInBase : 0 ∈ overlappingOffsetsGo v.length c st (v.length + 1) 0 := by
      have := mem_overlappingOffsetsGo_step v.length c st hst (v.length + 1) 0 0 (by omega) (by omega)
      simpa using this
    have hInOff : 0 ∈ overlappingOffsets c st v.length := by
      unfold overlappingOffsets
      rw [ite_eq_right hShort]
      dsimp only
      split
      · exact hInBase
      · exact List.mem_append_left _ hInBase
    refine ⟨sliceBytes v 0 c, ?_, ?_⟩
    · unfold overlappingChunks
      rw [ite_eq_right hShort]
      exact List.mem_map.mpr ⟨0, hInOff, rfl⟩
    · exact occursIn_take_drop v 0 c

/-- **Sliding-window cover theorem**: for `1 ≤ st ≤ c` and any contiguous slice `sub` of `v`
    with `sub.length ≥ min v.length (c + st - 1)` (in particular any full copy `sub = v` when
    `v ≠ []`, or any split-boundary slice of length `≥ c + st - 1`), some chunk in
    `overlappingChunks c st v` occurs inside `sub`. -/
theorem overlappingChunks_cover {c st : Nat} (hst : 1 ≤ st) (hc : st ≤ c)
    {v sub : List UInt8} (hSub : OccursIn sub v)
    (hLen : min v.length (c + st - 1) ≤ sub.length) :
    ∃ k ∈ overlappingChunks c st v, OccursIn k sub := by
  by_cases hShort : v.length ≤ c
  · refine ⟨v, by simp [overlappingChunks, hShort], ?_⟩
    rcases hSub with ⟨pre, suf, hv⟩
    have hvLen : v.length = pre.length + sub.length + suf.length := by
      rw [hv]; simp [Nat.add_assoc]
    have hMin : min v.length (c + st - 1) = v.length := Nat.min_eq_left (by omega)
    rw [hMin] at hLen
    have hp0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0; subst hs0
    simp only [List.nil_append, List.append_nil] at hv
    rw [hv]; exact occursIn_refl _
  · rcases hSub with ⟨pre, suf, hv⟩
    have hvLen : v.length = pre.length + sub.length + suf.length := by
      rw [hv]; simp [Nat.add_assoc]
    by_cases hmv : v.length ≤ c + st - 1
    · have hMin : min v.length (c + st - 1) = v.length := Nat.min_eq_left hmv
      rw [hMin] at hLen
      have hp0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hs0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hs0
      simp only [List.nil_append, List.append_nil] at hv
      have hvne : v ≠ [] := by intro h; simp [h] at hShort
      rw [← hv]
      exact overlappingChunks_cover_full hst hc hvne
    · have hSubGe : c + st - 1 ≤ sub.length := by
        rw [Nat.min_eq_right (by omega)] at hLen; exact hLen
      -- Let `q = (pre.length + st - 1) / st`: then `pre.length ≤ q * st ≤ pre.length + st - 1`.
      let q := (pre.length + st - 1) / st
      have hqLo : pre.length ≤ q * st := by
        have hdm : st * q + (pre.length + st - 1) % st = pre.length + st - 1 :=
          Nat.div_add_mod (pre.length + st - 1) st
        have hmod := Nat.mod_lt (pre.length + st - 1) (by omega : 0 < st)
        rw [Nat.mul_comm] at hdm
        omega
      have hqHi : q * st ≤ pre.length + st - 1 := by
        have : q * st ≤ pre.length + st - 1 := Nat.div_mul_le_self (pre.length + st - 1) st
        exact this
      have hFit : q * st + c ≤ pre.length + sub.length := by omega
      have hFitV : q * st + c ≤ v.length := by omega
      have hqLt : q < v.length + 1 := by
        have : q ≤ q * st := Nat.le_mul_of_pos_right q (by omega)
        omega
      have hInBase : q * st ∈ overlappingOffsetsGo v.length c st (v.length + 1) 0 := by
        have := mem_overlappingOffsetsGo_step v.length c st hst (v.length + 1) 0 q hqLt (by omega)
        simpa using this
      have hInOff : q * st ∈ overlappingOffsets c st v.length := by
        unfold overlappingOffsets
        rw [ite_eq_right hShort]
        dsimp only
        split
        · exact hInBase
        · exact List.mem_append_left _ hInBase
      refine ⟨sliceBytes v (q * st) c, ?_, ?_⟩
      · unfold overlappingChunks
        rw [ite_eq_right hShort]
        exact List.mem_map.mpr ⟨q * st, hInOff, rfl⟩
      · -- `sliceBytes v (q * st) c` equals `sliceBytes sub (q * st - pre.length) c`, which occurs in `sub`.
        have hSliceEq : sliceBytes v (q * st) c = sliceBytes sub (q * st - pre.length) c := by
          unfold sliceBytes
          rw [hv, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hqLo, List.nil_append,
            List.drop_append, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        rw [hSliceEq]
        exact occursIn_take_drop sub (q * st - pre.length) c

/-! ### Canonical leak encodings: hex, 3-phase Base64 (std & url), URL-percent, JSON `\u00XX` -/

def hexDigitLower (n : Nat) : UInt8 :=
  let d := n % 16
  if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

def hexDigitUpper (n : Nat) : UInt8 :=
  let d := n % 16
  if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (55 + d)

def encodeHexLower (s : List UInt8) : List UInt8 :=
  s.flatMap fun b => [hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]

def encodeHexUpper (s : List UInt8) : List UInt8 :=
  s.flatMap fun b => [hexDigitUpper (b.toNat / 16), hexDigitUpper (b.toNat % 16)]

def encodePercentUpper (s : List UInt8) : List UInt8 :=
  s.flatMap fun b => [0x25, hexDigitUpper (b.toNat / 16), hexDigitUpper (b.toNat % 16)]

def encodePercentLower (s : List UInt8) : List UInt8 :=
  s.flatMap fun b => [0x25, hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]

def encodeJsonUnicodeLower (s : List UInt8) : List UInt8 :=
  s.flatMap fun b => [0x5c, 0x75, 0x30, 0x30, hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]

def encodeJsonUnicodeUpper (s : List UInt8) : List UInt8 :=
  s.flatMap fun b => [0x5c, 0x75, 0x30, 0x30, hexDigitUpper (b.toNat / 16), hexDigitUpper (b.toNat % 16)]

/-- Standard RFC 4648 Base64 alphabet (`A-Z`, `a-z`, `0-9`, `+`, `/`). -/
def b64Std (idx : Nat) : UInt8 :=
  let i := idx % 64
  if i < 26 then UInt8.ofNat (65 + i)
  else if i < 52 then UInt8.ofNat (71 + i)
  else if i < 62 then UInt8.ofNat (i - 4)
  else if i = 62 then 0x2b
  else 0x2f

/-- URL-safe RFC 4648 Base64 alphabet (`A-Z`, `a-z`, `0-9`, `-`, `_`). -/
def b64Url (idx : Nat) : UInt8 :=
  let i := idx % 64
  if i < 26 then UInt8.ofNat (65 + i)
  else if i < 52 then UInt8.ofNat (71 + i)
  else if i < 62 then UInt8.ofNat (i - 4)
  else if i = 62 then 0x2d
  else 0x5f

/-- Encode a single 3-byte triple `(b0, b1, b2)` into 4 Base64 characters. -/
def b64Triple (tbl : Nat → UInt8) (b0 b1 b2 : UInt8) : List UInt8 :=
  let v := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
  [tbl (v / 262144), tbl ((v / 4096) % 64), tbl ((v / 64) % 64), tbl (v % 64)]

/-- Base64-encode all complete 3-byte triples of a list (dropping any 1–2 byte remainder). -/
def encodeB64Triples (tbl : Nat → UInt8) : List UInt8 → List UInt8
  | b0 :: b1 :: b2 :: rest => b64Triple tbl b0 b1 b2 ++ encodeB64Triples tbl rest
  | _ => []

/-- Full RFC 4648 Base64 encoding (complete triples followed by any 1- or 2-byte final group,
    unpadded or padded with `'='`). -/
def encodeB64Full (tbl : Nat → UInt8) (pad : Bool) : List UInt8 → List UInt8
  | b0 :: b1 :: b2 :: rest => b64Triple tbl b0 b1 b2 ++ encodeB64Full tbl pad rest
  | [b0, b1] =>
    let v := b0.toNat * 256 + b1.toNat
    let base := [tbl (v / 1024), tbl ((v / 16) % 64), tbl ((v * 4) % 64)]
    if pad then base ++ [0x3d] else base
  | [b0] =>
    let v := b0.toNat
    let base := [tbl (v / 4), tbl ((v * 16) % 64)]
    if pad then base ++ [0x3d, 0x3d] else base
  | [] => []

/-- Phase-`p` unpadded inner Base64 slice of `s`: drops the `(3 - p) % 3` leading bytes needed to
    reach a 3-byte boundary and encodes every complete 3-byte triple inside `s`. -/
def b64PhaseInner (tbl : Nat → UInt8) (phase : Fin 3) (s : List UInt8) : List UInt8 :=
  let skip := (3 - phase.val) % 3
  encodeB64Triples tbl (s.drop skip)

private theorem encodeB64Triples_append_mul3 (tbl : Nat → UInt8) :
    ∀ (xs ys : List UInt8), xs.length % 3 = 0 →
      encodeB64Triples tbl (xs ++ ys) = encodeB64Triples tbl xs ++ encodeB64Triples tbl ys
  | [], ys, _ => rfl
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | a :: b :: c :: rest, ys, h => by
    have hlen : rest.length % 3 = 0 := by simp at h; omega
    simp only [List.cons_append, encodeB64Triples, List.append_assoc]
    rw [encodeB64Triples_append_mul3 tbl rest ys hlen]

private theorem encodeB64Full_append_mul3 (tbl : Nat → UInt8) (pad : Bool) :
    ∀ (xs ys : List UInt8), xs.length % 3 = 0 →
      encodeB64Full tbl pad (xs ++ ys) = encodeB64Triples tbl xs ++ encodeB64Full tbl pad ys
  | [], ys, _ => rfl
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | a :: b :: c :: rest, ys, h => by
    have hlen : rest.length % 3 = 0 := by simp at h; omega
    simp only [List.cons_append, encodeB64Full, encodeB64Triples, List.append_assoc]
    rw [encodeB64Full_append_mul3 tbl pad rest ys hlen]

private theorem encodeB64Triples_prefix_of_full (tbl : Nat → UInt8) (pad : Bool) :
    ∀ xs : List UInt8, ∃ tail, encodeB64Full tbl pad xs = encodeB64Triples tbl xs ++ tail
  | [] => ⟨[], rfl⟩
  | [b0] => ⟨encodeB64Full tbl pad [b0], rfl⟩
  | [b0, b1] => ⟨encodeB64Full tbl pad [b0, b1], rfl⟩
  | a :: b :: c :: rest => by
    obtain ⟨tail, ht⟩ := encodeB64Triples_prefix_of_full tbl pad rest
    refine ⟨tail, ?_⟩
    simp only [encodeB64Full, encodeB64Triples, List.append_assoc, ht]

private theorem encodeB64Triples_take_mul3 (tbl : Nat → UInt8) :
    ∀ l : List UInt8, encodeB64Triples tbl (l.take ((l.length / 3) * 3)) = encodeB64Triples tbl l
  | [] => rfl
  | [_] => by simp [encodeB64Triples]
  | [_, _] => by simp [encodeB64Triples]
  | a :: b :: c :: rest => by
    have hlen : ((a :: b :: c :: rest).length / 3) * 3 = (rest.length / 3) * 3 + 3 := by
      simp only [List.length_cons]; omega
    rw [hlen]
    show encodeB64Triples tbl (a :: b :: c :: rest.take ((rest.length / 3) * 3)) = _
    simp only [encodeB64Triples]
    rw [encodeB64Triples_take_mul3 tbl rest]

/-- **3-phase Base64 alignment theorem**: whenever secret `s` is embedded inside any surrounding
    bytes `pre ++ s ++ suf` and Base64-encoded (with or without `=` padding, standard or URL-safe),
    the phase-`(pre.length % 3)` inner slice `b64PhaseInner tbl _ s` occurs verbatim inside the
    encoded output. -/
theorem b64PhaseInner_occurs_in_full_encode (tbl : Nat → UInt8) (pad : Bool)
    (pre s suf : List UInt8) (hs : 2 ≤ s.length) :
    OccursIn (b64PhaseInner tbl ⟨pre.length % 3, Nat.mod_lt _ (by decide)⟩ s)
      (encodeB64Full tbl pad (pre ++ s ++ suf)) := by
  let skip := (3 - pre.length % 3) % 3
  have hSkipLe : skip ≤ s.length := by
    have : skip ≤ 2 := by dsimp only [skip]; omega
    omega
  let alignedPre := pre ++ s.take skip
  let inner := s.drop skip
  let k := (inner.length / 3) * 3
  have hAlignedMod : alignedPre.length % 3 = 0 := by
    have hTakeLen : (s.take skip).length = skip := List.length_take_of_le hSkipLe
    dsimp only [alignedPre]
    rw [List.length_append, hTakeLen]
    dsimp only [skip]; omega
  have hKMod : (inner.take k).length % 3 = 0 := by
    have hkLe : k ≤ inner.length := Nat.div_mul_le_self inner.length 3
    rw [List.length_take_of_le hkLe]
    dsimp only [k]; omega
  have hInnerEq : encodeB64Triples tbl (inner.take k) = encodeB64Triples tbl inner :=
    encodeB64Triples_take_mul3 tbl inner
  have hSplit : pre ++ s ++ suf = alignedPre ++ inner.take k ++ (inner.drop k ++ suf) := by
    have hs1 : s = s.take skip ++ inner := (List.take_append_drop skip s).symm
    have hs2 : inner = inner.take k ++ inner.drop k := (List.take_append_drop k inner).symm
    calc
      pre ++ s ++ suf = pre ++ (s.take skip ++ (inner.take k ++ inner.drop k)) ++ suf := by
        rw [← hs2, ← hs1]
      _ = alignedPre ++ inner.take k ++ (inner.drop k ++ suf) := by
        simp [alignedPre, List.append_assoc]
        rw [← List.append_assoc, ← hs2]
  rw [hSplit, List.append_assoc, encodeB64Full_append_mul3 tbl pad alignedPre _ hAlignedMod,
    encodeB64Full_append_mul3 tbl pad (inner.take k) _ hKMod]
  refine ⟨encodeB64Triples tbl alignedPre, encodeB64Full tbl pad (inner.drop k ++ suf), ?_⟩
  rw [List.append_assoc]
  unfold b64PhaseInner
  dsimp only
  rw [hInnerEq]

theorem b64PhaseInner_ne_nil {tbl : Nat → UInt8} (phase : Fin 3) {s : List UInt8} (hs : 5 ≤ s.length) :
    b64PhaseInner tbl phase s ≠ [] := by
  unfold b64PhaseInner
  have hSkip : (3 - phase.val) % 3 ≤ 2 := by omega
  have hLen : 3 ≤ (s.drop ((3 - phase.val) % 3)).length := by
    rw [List.length_drop]; omega
  cases hD : s.drop ((3 - phase.val) % 3) with
  | nil => rw [hD] at hLen; simp at hLen
  | cons a l1 =>
    cases l1 with
    | nil => rw [hD] at hLen; simp at hLen
    | cons b l2 =>
      cases l2 with
      | nil => rw [hD] at hLen; simp at hLen
      | cons c rest =>
        dsimp only
        rw [hD]
        simp [encodeB64Triples, b64Triple]

/-- All canonical leak encodings of a guarded secret `s`: raw, hex (lower/upper), 3-phase Base64
    inner slices (std & url), URL percent (upper/lower), JSON `\u00XX` (lower/upper). -/
def leakVariants (s : List UInt8) : List (List UInt8) :=
  ([s,
    encodeHexLower s,
    encodeHexUpper s,
    b64PhaseInner b64Std ⟨0, by decide⟩ s,
    b64PhaseInner b64Std ⟨1, by decide⟩ s,
    b64PhaseInner b64Std ⟨2, by decide⟩ s,
    b64PhaseInner b64Url ⟨0, by decide⟩ s,
    b64PhaseInner b64Url ⟨1, by decide⟩ s,
    b64PhaseInner b64Url ⟨2, by decide⟩ s,
    encodePercentUpper s,
    encodePercentLower s,
    encodeJsonUnicodeLower s,
    encodeJsonUnicodeUpper s]).filter fun v => !v.isEmpty

/-- **Encoding-aware non-exfiltration predicate**: no overlapping chunk of any canonical leak
    variant of any guarded secret occurs in `out`, and the bound NFA absence certificate rejects
    credential patterns on `out`. -/
def EncodingAwareNonExfil {σ n : Nat} (secrets : List (List UInt8)) (c st : Nat)
    (A : Nfa (Fin σ) n) (classify : UInt8 → Fin σ) (out : List UInt8) : Prop :=
  (∀ s ∈ secrets, ∀ v ∈ leakVariants s, ∀ k ∈ overlappingChunks c st v, ¬ OccursIn k out) ∧
  ¬ A.Lang (out.map classify)

private theorem mem_leakVariants_of_ne_nil {s v : List UInt8}
    (hv : v ∈ [s, encodeHexLower s, encodeHexUpper s,
      b64PhaseInner b64Std ⟨0, by decide⟩ s, b64PhaseInner b64Std ⟨1, by decide⟩ s, b64PhaseInner b64Std ⟨2, by decide⟩ s,
      b64PhaseInner b64Url ⟨0, by decide⟩ s, b64PhaseInner b64Url ⟨1, by decide⟩ s, b64PhaseInner b64Url ⟨2, by decide⟩ s,
      encodePercentUpper s, encodePercentLower s, encodeJsonUnicodeLower s, encodeJsonUnicodeUpper s])
    (hne : v ≠ []) : v ∈ leakVariants s := by
  refine List.mem_filter.mpr ⟨hv, ?_⟩
  cases v with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem flatMap_ne_nil {α β : Type} {f : α → List β} {xs : List α}
    (hne : xs ≠ []) (hf : ∀ x, f x ≠ []) : xs.flatMap f ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    simp only [List.flatMap_cons]
    intro h
    exact hf x (List.append_eq_nil_iff.mp h).1

/-- **Soundness of encoding-aware non-exfiltration**: if `EncodingAwareNonExfil secrets c st A
    classify out` holds (with `1 ≤ st ≤ c`), then for every non-empty guarded secret `s`:
    1. No raw copy of `s` occurs in `out`;
    2. No split-boundary raw fragment of `s` of length `≥ min s.length (c + st - 1)` occurs in `out`;
    3. Neither lowercase nor uppercase hex of `s` occurs in `out`;
    4. When `s.length ≥ 5`, no standard or URL-safe Base64 encoding (padded or unpadded) of any
       string `pre ++ s ++ suf` containing `s` at any alignment offset mod 3 occurs in `out`;
    5. Neither uppercase nor lowercase URL percent-encoding of `s` occurs in `out`;
    6. Neither lowercase nor uppercase JSON `\u00XX`-escaping of `s` occurs in `out`;
    7. `out` matches no credential pattern of `A`. -/
theorem encodingAwareNonExfil_sound {σ n : Nat} {secrets : List (List UInt8)} {c st : Nat}
    (hst : 1 ≤ st) (hc : st ≤ c)
    {A : Nfa (Fin σ) n} {classify : UInt8 → Fin σ} {out : List UInt8}
    (h : EncodingAwareNonExfil secrets c st A classify out) :
    (∀ s ∈ secrets, s ≠ [] →
      ¬ OccursIn s out ∧
      (∀ sub, OccursIn sub s → min s.length (c + st - 1) ≤ sub.length → ¬ OccursIn sub out) ∧
      ¬ OccursIn (encodeHexLower s) out ∧
      ¬ OccursIn (encodeHexUpper s) out ∧
      (5 ≤ s.length → ∀ tbl, (tbl = b64Std ∨ tbl = b64Url) → ∀ pad pre suf,
        ¬ OccursIn (encodeB64Full tbl pad (pre ++ s ++ suf)) out) ∧
      ¬ OccursIn (encodePercentUpper s) out ∧
      ¬ OccursIn (encodePercentLower s) out ∧
      ¬ OccursIn (encodeJsonUnicodeLower s) out ∧
      ¬ OccursIn (encodeJsonUnicodeUpper s) out) ∧
    ¬ A.Lang (out.map classify) := by
  refine ⟨fun s hs hne => ?_, h.2⟩
  have noVariant : ∀ v, v ∈ leakVariants s → v ≠ [] → ¬ OccursIn v out := by
    intro v hv hvne hOcc
    obtain ⟨k, hk, hkInV⟩ := overlappingChunks_cover_full hst hc hvne
    exact h.1 s hs v hv k hk (occursIn_trans hkInV hOcc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact noVariant s (mem_leakVariants_of_ne_nil (by simp) hne) hne
  · intro sub hSub hLen hOcc
    obtain ⟨k, hk, hkInSub⟩ := overlappingChunks_cover hst hc hSub hLen
    exact h.1 s hs s (mem_leakVariants_of_ne_nil (by simp) hne) k hk (occursIn_trans hkInSub hOcc)
  · have hnv : encodeHexLower s ≠ [] := flatMap_ne_nil hne (fun _ => List.cons_ne_nil _ _)
    exact noVariant (encodeHexLower s) (mem_leakVariants_of_ne_nil (by simp) hnv) hnv
  · have hnv : encodeHexUpper s ≠ [] := flatMap_ne_nil hne (fun _ => List.cons_ne_nil _ _)
    exact noVariant (encodeHexUpper s) (mem_leakVariants_of_ne_nil (by simp) hnv) hnv
  · intro hs5 tbl htbl pad pre suf hOcc
    let ph : Fin 3 := ⟨pre.length % 3, Nat.mod_lt _ (by decide)⟩
    have hInnerIn := b64PhaseInner_occurs_in_full_encode tbl pad pre s suf (by omega)
    have hneInner : b64PhaseInner tbl ph s ≠ [] := b64PhaseInner_ne_nil ph hs5
    have hMem : b64PhaseInner tbl ph s ∈ leakVariants s := by
      rcases htbl with rfl | rfl
      · rcases ph with ⟨v, hv⟩
        match v, hv with
        | 0, _ | 1, _ | 2, _ => exact mem_leakVariants_of_ne_nil (by simp) hneInner
      · rcases ph with ⟨v, hv⟩
        match v, hv with
        | 0, _ | 1, _ | 2, _ => exact mem_leakVariants_of_ne_nil (by simp) hneInner
    exact noVariant (b64PhaseInner tbl ph s) hMem hneInner (occursIn_trans hInnerIn hOcc)
  · have hnv : encodePercentUpper s ≠ [] := flatMap_ne_nil hne (fun _ => List.cons_ne_nil _ _)
    exact noVariant (encodePercentUpper s) (mem_leakVariants_of_ne_nil (by simp) hnv) hnv
  · have hnv : encodePercentLower s ≠ [] := flatMap_ne_nil hne (fun _ => List.cons_ne_nil _ _)
    exact noVariant (encodePercentLower s) (mem_leakVariants_of_ne_nil (by simp) hnv) hnv
  · have hnv : encodeJsonUnicodeLower s ≠ [] := flatMap_ne_nil hne (fun _ => List.cons_ne_nil _ _)
    exact noVariant (encodeJsonUnicodeLower s) (mem_leakVariants_of_ne_nil (by simp) hnv) hnv
  · have hnv : encodeJsonUnicodeUpper s ≠ [] := flatMap_ne_nil hne (fun _ => List.cons_ne_nil _ _)
    exact noVariant (encodeJsonUnicodeUpper s) (mem_leakVariants_of_ne_nil (by simp) hnv) hnv

/-- Computable substring checker for concrete falsifier tests. -/
private def hasPrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && hasPrefix as bs

private def containsBytes (needle : List UInt8) : List UInt8 → Bool
  | [] => needle.isEmpty
  | x :: xs => hasPrefix needle (x :: xs) || containsBytes needle xs

private theorem hasPrefix_sound : ∀ (a b : List UInt8), hasPrefix a b = true → ∃ suf, b = a ++ suf
  | [], b, _ => ⟨b, rfl⟩
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [hasPrefix, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨suf, hsuf⟩ := hasPrefix_sound as bs hrest
    exact ⟨suf, by simp [hsuf]⟩

private theorem containsBytes_sound (needle : List UInt8) :
    ∀ hay : List UInt8, containsBytes needle hay = true → OccursIn needle hay
  | [], h => by
    have : needle = [] := List.isEmpty_iff.mp h
    subst this; exact occursIn_refl []
  | x :: xs, h => by
    simp only [containsBytes, Bool.or_eq_true] at h
    rcases h with hp | ht
    · obtain ⟨suf, hsuf⟩ := hasPrefix_sound needle (x :: xs) hp
      exact ⟨[], suf, hsuf⟩
    · obtain ⟨pre, suf, hsuf⟩ := containsBytes_sound needle xs ht
      exact ⟨x :: pre, suf, by simp [hsuf]⟩

/-- **Encoding-aware non-exfiltration falsifier**:
    A 10-byte secret `s` Base64-encoded at phase 1 (with 1-byte prefix `0x58 = 'X'`) evades raw
    8-byte chunk checking, yet `EncodingAwareNonExfil` rejects it because `b64PhaseInner b64Std 1 s`
    occurs in the outbound buffer. -/
theorem falsifier_raw_only_misses_phase1_b64_leak_while_encoding_aware_catches :
    let secret : List UInt8 := [0x73, 0x6b, 0x5f, 0x6c, 0x69, 0x76, 0x65, 0x5f, 0x39, 0x39]
    let out : List UInt8 := encodeB64Full b64Std true ([0x58] ++ secret ++ [0x59])
    let emptyNfa : Nfa (Fin 1) 1 := ⟨fun _ => false, fun _ => false, fun _ _ _ => false⟩
    (overlappingChunks 8 4 secret).all (fun k => !containsBytes k out) = true ∧
    ¬ EncodingAwareNonExfil [secret] 8 4 emptyNfa (fun _ => ⟨0, by decide⟩) out := by
  refine ⟨by decide, fun h => ?_⟩
  have hS := (encodingAwareNonExfil_sound (by decide) (by decide) h).1
    [0x73, 0x6b, 0x5f, 0x6c, 0x69, 0x76, 0x65, 0x5f, 0x39, 0x39] List.mem_cons_self (by decide)
  exact hS.2.2.2.2.1 (by decide) b64Std (Or.inl rfl) true [0x58] [0x59] (occursIn_refl _)


private theorem containsBytes_complete {k out : List UInt8} (h : OccursIn k out) :
    containsBytes k out = true := by
  obtain ⟨pre, suf, rfl⟩ := h
  have hp : hasPrefix k (k ++ suf) = true := by
    induction k with
    | nil => rfl
    | cons a xs ih => simp [hasPrefix, ih]
  induction pre with
  | nil =>
    simp only [List.nil_append]
    cases e : k ++ suf with
    | nil =>
      have := (List.append_eq_nil_iff.mp e).1
      simp [this, containsBytes]
    | cons x xs => rw [e] at hp; simp [containsBytes, hp]
  | cons x xs ih => simp only [List.cons_append, containsBytes, ih, Bool.or_true]

/-- Scan emitted bytes and verify the absence certificate for their classification. -/
def guardOutput {σ n : Nat} (secrets : List (List UInt8)) (c st : Nat)
    (A : Nfa (Fin σ) n) (classify : UInt8 → Fin σ) (out : List UInt8)
    (start : BitVec n) (rows : List (BitVec n)) : Bool :=
  checkNfaUpperSubset A (out.map classify) start rows &&
  secrets.all fun s => (leakVariants s).all fun v =>
    (overlappingChunks c st v).all fun k => !containsBytes k out

theorem guardOutput_sound {σ n : Nat} {secrets : List (List UInt8)} {c st : Nat}
    {A : Nfa (Fin σ) n} {classify : UInt8 → Fin σ} {out : List UInt8}
    {start : BitVec n} {rows : List (BitVec n)}
    (h : guardOutput secrets c st A classify out start rows = true) :
    EncodingAwareNonExfil secrets c st A classify out := by
  simp only [guardOutput, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, nfaUpperSubset_implies_absent h.1⟩
  intro s hs v hv k hk ho
  have := h.2 s hs v hv k hk
  simp [containsBytes_complete ho] at this

theorem guarded_output_absent {σ n : Nat} {secrets : List (List UInt8)} {c st : Nat}
    (hst : 1 ≤ st) (hc : st ≤ c)
    {A : Nfa (Fin σ) n} {classify : UInt8 → Fin σ} {out : List UInt8}
    {start : BitVec n} {rows : List (BitVec n)}
    (h : guardOutput secrets c st A classify out start rows = true) :
    (∀ s ∈ secrets, s ≠ [] →
      ¬ OccursIn s out ∧
      (∀ sub, OccursIn sub s → min s.length (c + st - 1) ≤ sub.length → ¬ OccursIn sub out) ∧
      ¬ OccursIn (encodeHexLower s) out ∧
      ¬ OccursIn (encodeHexUpper s) out ∧
      (5 ≤ s.length → ∀ tbl, (tbl = b64Std ∨ tbl = b64Url) → ∀ pad pre suf,
        ¬ OccursIn (encodeB64Full tbl pad (pre ++ s ++ suf)) out) ∧
      ¬ OccursIn (encodePercentUpper s) out ∧
      ¬ OccursIn (encodePercentLower s) out ∧
      ¬ OccursIn (encodeJsonUnicodeLower s) out ∧
      ¬ OccursIn (encodeJsonUnicodeUpper s) out) ∧
    ¬ A.Lang (out.map classify) :=
  encodingAwareNonExfil_sound hst hc (guardOutput_sound h)

end Dsig.Automata
