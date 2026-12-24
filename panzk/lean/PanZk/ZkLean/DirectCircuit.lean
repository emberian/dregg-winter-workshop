-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ParetoRatchetFloor

/-!
# PanZk.ZkLean.DirectCircuit — a circuit whose private wires anybody works out

`Accepts vk i o` says that the update from `i` to `o` has private wires. It does not say what they are. `lockedPay n` makes the payment that four
rows of `fourPays` make, and asks for two factors of `n` besides. If `n` has them the two accept the same updates and the second costs less, so
`Ratchets` holds (`locked_ratchets`), and an account that takes it as an improvement can be paid out of by nobody but its author.

`direct vk` is a computation on the circuit alone. It takes a row with its input known, whatever it is (and its output, if there is one row), and
lets each gate fix its third wire from two: by a sum, a difference, a product, or a quotient by a number that is not zero. It carries the least and the
most that each wire can be, and says yes if every wire is found and is below `2 ^ 64`. `vk_refine::CircuitDesc::is_direct` is this computation, and the
ledger puts no other circuit in force.

* `direct_wires`: an accepted update between words has the wires `wires vk i o`, which are computed from the two counts, and all of them are words.
* `accepts_iff_wires`: so whether a direct circuit accepts an update is decided by one evaluation of its gates.
* `locked_not_direct`, `past_words_not_direct`: the circuit that asks for factors is not direct, nor one with a wire that is `2 ^ 65`.
-/

namespace PanZk.ZkLean.DirectCircuit

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc CircuitSat wireVal gateSat gatesSat rowsSat add mul)
open PanZk.ZkLean.VaultFloor (add_eq mul_eq)
open PanZk.ZkLean.ParetoRatchetFloor (Accepts Ratchets ratchets_iff cost steps reads)

deriving instance DecidableEq for Wire

/-! ## The computation -/

/-- The most that a word holds. -/
def word : Nat := 2 ^ 64 - 1

/-- The least and the most that a wire can be. -/
abbrev Bounds := Nat × Nat

def get {β : Type} : List (Wire × β) → Wire → Option β
  | [], _ => none
  | (y, b) :: l, x => if x = y then some b else get l x

def known (K : List (Wire × Bounds)) : Wire → Option Bounds
  | .lit n => some (n, n)
  | .inp => get K .inp
  | .out => get K .out
  | .wit k => get K (.wit k)

def value (V : List (Wire × Nat)) : Wire → Nat
  | .lit n => n
  | .inp => (get V .inp).getD 0
  | .out => (get V .out).getD 0
  | .wit k => (get V (.wit k)).getD 0

inductive Op where
  | sum
  | diff
  | prod
  | quot

/-- The wire `x` is found from `a` and `b`. -/
structure Fill where
  x : Wire
  op : Op
  a : Wire
  b : Wire

def Fill.eval (f : Fill) (V : List (Wire × Nat)) : Nat :=
  match f.op with
  | .sum => value V f.a + value V f.b
  | .diff => value V f.a - value V f.b
  | .prod => value V f.a * value V f.b
  | .quot => value V f.a / value V f.b

/-- `c - a`. The least is over the most if `c` is always the smaller. -/
def less (c a : Bounds) : Bounds := if c.2 < a.1 then (1, 0) else (c.1 - a.2, c.2 - a.1)

/-- `c / a` for an `a` that is not zero and divides `c`. -/
def part (c a : Bounds) : Bounds := ((c.1 + a.2 - 1) / a.2, c.2 / a.1)

/-- What a gate says of a wire that is not known, if it knows its two others. -/
def fillOf (K : List (Wire × Bounds)) : Gate → Option (Fill × Bounds)
  | .add a b c =>
    match known K a, known K b, known K c with
    | some p, some q, none => some (⟨c, .sum, a, b⟩, (p.1 + q.1, p.2 + q.2))
    | some p, none, some r => some (⟨b, .diff, c, a⟩, less r p)
    | none, some q, some r => some (⟨a, .diff, c, b⟩, less r q)
    | _, _, _ => none
  | .mul a b c =>
    match known K a, known K b, known K c with
    | some p, some q, none => some (⟨c, .prod, a, b⟩, (p.1 * q.1, p.2 * q.2))
    | some p, none, some r => if 0 < p.1 then some (⟨b, .quot, c, a⟩, part r p) else none
    | none, some q, some r => if 0 < q.1 then some (⟨a, .quot, c, b⟩, part r q) else none
    | _, _, _ => none

/-- What is known, and how it was found. -/
abbrev Found := List (Wire × Bounds) × List Fill

/-- One gate. `none`: no update satisfies the circuit. A wire that this gate lets go past a word stays open, since another may bound it. -/
def take (s : Found) (g : Gate) : Option Found :=
  match fillOf s.1 g with
  | none => some s
  | some (f, b) =>
    if b.2 < b.1 then none else
      match f.x with
      | .out => if word < b.1 then none else some ((.out, (b.1, min b.2 word)) :: s.1, s.2 ++ [f])
      | .wit k => if b.2 ≤ word then some ((.wit k, b) :: s.1, s.2 ++ [f]) else some s
      | _ => some s

def pass : Gates → Found → Option Found
  | .nil, s => some s
  | .cons g gs, s => (take s g).bind (pass gs)

def grow (gs : Gates) : Nat → Found → Option Found
  | 0, s => some s
  | n + 1, s => (pass gs s).bind (grow gs n)

def count : Gates → Nat
  | .nil => 0
  | .cons _ gs => count gs + 1

def knownGate (K : List (Wire × Bounds)) : Gate → Bool
  | .add a b c | .mul a b c => (known K a).isSome && ((known K b).isSome && (known K c).isSome)

def allKnown (K : List (Wire × Bounds)) : Gates → Bool
  | .nil => true
  | .cons g gs => knownGate K g && allKnown K gs

/-- What is known of a row before its gates. -/
def start (rows : Nat) : List (Wire × Bounds) :=
  if rows = 1 then [(.inp, (0, word)), (.out, (0, word))] else [(.inp, (0, word))]

/-- How each wire of a row is found. Each pass finds a wire or changes nothing, and a gate has three. -/
def plan (rows : Nat) (gs : Gates) : Option (List Fill) :=
  match grow gs (3 * count gs) (start rows, []) with
  | some s => if (known s.1 .out).isSome && allKnown s.1 gs then some s.2 else none
  | none => none

/-- Some gate says `input + x = output`, so no pin is more than the last. -/
def rises : Gates → Bool
  | .nil => false
  | .cons (.add .inp _ .out) _ => true
  | .cons (.add _ .inp .out) _ => true
  | .cons _ gs => rises gs

/-- **Every private wire of every update follows from the two counts, within 64 bits.** -/
def direct : CircuitDesc → Bool
  | .mk rows gs => rows == 0 || ((rows == 1 || rises gs) && (plan rows gs).isSome)

def run (P : List Fill) (V : List (Wire × Nat)) : List (Wire × Nat) := P.foldl (fun V f => (f.x, f.eval V) :: V) V

/-- The pin before row `j`. -/
def pins (P : List Fill) (i : Nat) : Nat → Nat
  | 0 => i
  | j + 1 => value (run P [(.inp, pins P i j)]) .out

/-- What a row begins with. -/
def startV (rows : Nat) (P : List Fill) (i o j : Nat) : List (Wire × Nat) :=
  if rows = 1 then [(.inp, i), (.out, o)] else [(.inp, pins P i j)]

/-- **The private wires that the counts `i` and `o` give**: wire `k` of row `j`. -/
def wires : CircuitDesc → Nat → Nat → Nat → Nat → Nat
  | .mk rows gs, i, o, j, k =>
    match plan rows gs with
    | some P => value (run P (startV rows P i o j)) (.wit k)
    | none => 0

def rowsOf : CircuitDesc → Nat
  | .mk rows _ => rows

/-! ## What it finds is there -/

section Row

variable {i o : Nat} {w : Nat → Nat}

/-- What is known holds of the row's wires, and the values found are theirs. -/
structure Good (i o : Nat) (w : Nat → Nat) (K : List (Wire × Bounds)) (V : List (Wire × Nat)) : Prop where
  val : ∀ x b, get K x = some b → get V x = some (wireVal i o w x) ∧ b.1 ≤ wireVal i o w x ∧ wireVal i o w x ≤ b.2
  small : ∀ x v, get V x = some v → v ≤ word

theorem Good.known_ok {K : List (Wire × Bounds)} {V : List (Wire × Nat)} (h : Good i o w K V) {x : Wire} {b : Bounds}
    (e : known K x = some b) : value V x = wireVal i o w x ∧ b.1 ≤ wireVal i o w x ∧ wireVal i o w x ≤ b.2 := by
  cases x with
  | lit n => cases e; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | inp => obtain ⟨a, r⟩ := h.val _ _ e; exact ⟨by simp [value, a], r⟩
  | out => obtain ⟨a, r⟩ := h.val _ _ e; exact ⟨by simp [value, a], r⟩
  | wit k => obtain ⟨a, r⟩ := h.val _ _ e; exact ⟨by simp [value, a], r⟩

theorem Good.value_small {K : List (Wire × Bounds)} {V : List (Wire × Nat)} (h : Good i o w K V) (k : Nat) :
    value V (.wit k) ≤ word := by
  simp only [value]
  cases e : get V (.wit k) with
  | none => exact Nat.zero_le _
  | some v => exact h.small _ _ e

theorem Good.push {K : List (Wire × Bounds)} {V : List (Wire × Nat)} (h : Good i o w K V) {x : Wire} {b : Bounds}
    (lo : b.1 ≤ wireVal i o w x) (hi : wireVal i o w x ≤ b.2) (hw : wireVal i o w x ≤ word) :
    Good i o w ((x, b) :: K) ((x, wireVal i o w x) :: V) := by
  constructor
  · intro y c e
    simp only [get] at e ⊢
    split at e
    · next q => cases e; subst q; simp [lo, hi]
    · next q => rw [ite_eq_right q]; exact h.val _ _ e
  · intro y v e
    simp only [get] at e
    split at e
    · cases e; exact hw
    · exact h.small _ _ e

theorem less_ok {x a c : Nat} {r p : Bounds} (e : x + a = c) (c1 : r.1 ≤ c) (c2 : c ≤ r.2) (a1 : p.1 ≤ a) (a2 : a ≤ p.2) :
    (less r p).1 ≤ x ∧ x ≤ (less r p).2 := by
  unfold less
  split <;> simp only <;> omega

theorem part_ok {x a c : Nat} {r p : Bounds} (e : a * x = c) (pos : 0 < p.1) (c1 : r.1 ≤ c) (c2 : c ≤ r.2) (a1 : p.1 ≤ a) (a2 : a ≤ p.2) :
    (part r p).1 ≤ x ∧ x ≤ (part r p).2 := by
  have p2 : 0 < p.2 := by omega
  constructor
  · show (r.1 + p.2 - 1) / p.2 ≤ x
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul p2, Nat.succ_mul]
    have : a * x ≤ x * p.2 := by rw [Nat.mul_comm a x]; exact Nat.mul_le_mul_left _ a2
    omega
  · show x ≤ r.2 / p.1
    rw [Nat.le_div_iff_mul_le pos]
    have : x * p.1 ≤ a * x := by rw [Nat.mul_comm a x]; exact Nat.mul_le_mul_left _ a1
    omega

/-- A satisfied gate fixes the third wire as it says. -/
theorem fillOf_ok {K : List (Wire × Bounds)} {V : List (Wire × Nat)} (h : Good i o w K V) {g : Gate} (sat : gateSat i o w g)
    {f : Fill} {b : Bounds} (e : fillOf K g = some (f, b)) :
    f.eval V = wireVal i o w f.x ∧ b.1 ≤ wireVal i o w f.x ∧ wireVal i o w f.x ≤ b.2 := by
  cases g with
  | add x y z =>
    have s : wireVal i o w x + wireVal i o w y = wireVal i o w z := by rw [← add_eq]; exact sat
    simp only [fillOf] at e
    split at e
    · next p q hp hq _ =>
      cases e; obtain ⟨u, u1, u2⟩ := h.known_ok hp; obtain ⟨v, v1, v2⟩ := h.known_ok hq
      simp only [Fill.eval, u, v]; omega
    · next p r hp _ hr =>
      cases e; obtain ⟨u, u1, u2⟩ := h.known_ok hp; obtain ⟨v, v1, v2⟩ := h.known_ok hr
      exact ⟨by show value V z - value V x = wireVal i o w y; omega, less_ok (x := wireVal i o w y) (by omega) v1 v2 u1 u2⟩
    · next q r _ hq hr =>
      cases e; obtain ⟨u, u1, u2⟩ := h.known_ok hq; obtain ⟨v, v1, v2⟩ := h.known_ok hr
      exact ⟨by show value V z - value V y = wireVal i o w x; omega, less_ok s v1 v2 u1 u2⟩
    · cases e
  | mul x y z =>
    have s : wireVal i o w x * wireVal i o w y = wireVal i o w z := by rw [← mul_eq]; exact sat
    simp only [fillOf] at e
    split at e
    · next p q hp hq _ =>
      cases e; obtain ⟨u, u1, u2⟩ := h.known_ok hp; obtain ⟨v, v1, v2⟩ := h.known_ok hq
      refine ⟨by simp only [Fill.eval, u, v]; exact s, ?_, ?_⟩
      · rw [← s]; exact Nat.mul_le_mul u1 v1
      · rw [← s]; exact Nat.mul_le_mul u2 v2
    · next p r hp _ hr =>
      split at e
      · next pos =>
        cases e; obtain ⟨u, u1, u2⟩ := h.known_ok hp; obtain ⟨v, v1, v2⟩ := h.known_ok hr
        refine ⟨?_, part_ok s pos v1 v2 u1 u2⟩
        simp only [Fill.eval, u, v]; rw [← s]; exact Nat.mul_div_cancel_left _ (Nat.lt_of_lt_of_le pos u1)
      · cases e
    · next q r _ hq hr =>
      split at e
      · next pos =>
        cases e; obtain ⟨u, u1, u2⟩ := h.known_ok hq; obtain ⟨v, v1, v2⟩ := h.known_ok hr
        refine ⟨?_, part_ok (by rw [Nat.mul_comm]; exact s) pos v1 v2 u1 u2⟩
        simp only [Fill.eval, u, v]; rw [← s]; exact Nat.mul_div_cancel _ (Nat.lt_of_lt_of_le pos u1)
      · cases e
    · cases e

theorem run_snoc (P : List Fill) (f : Fill) (V : List (Wire × Nat)) : run (P ++ [f]) V = (f.x, f.eval (run P V)) :: run P V := by
  simp [run]

theorem take_ok {V : List (Wire × Nat)} (ho : o ≤ word) {s t : Found} (h : Good i o w s.1 (run s.2 V)) {g : Gate} (sat : gateSat i o w g)
    (e : take s g = some t) : Good i o w t.1 (run t.2 V) := by
  unfold take at e
  split at e
  · cases e; exact h
  · next f b hf =>
    obtain ⟨v, lo, hi⟩ := fillOf_ok h sat hf
    split at e
    · cases e
    · split at e
      · next hx =>
        split at e
        · cases e
        · cases e
          simp only [run_snoc, v]
          rw [hx] at lo hi ⊢
          have ow : wireVal i o w .out ≤ word := ho
          exact h.push lo (Nat.le_min.2 ⟨hi, ow⟩) ow
      · next k hx =>
        split at e
        · next hb =>
          cases e
          simp only [run_snoc, v]
          rw [hx] at lo hi ⊢
          exact h.push lo hi (Nat.le_trans hi hb)
        · cases e; exact h
      · cases e; exact h

theorem pass_ok {V : List (Wire × Nat)} (ho : o ≤ word) : ∀ (gs : Gates) {s t : Found}, Good i o w s.1 (run s.2 V) → gatesSat i o w gs →
    pass gs s = some t → Good i o w t.1 (run t.2 V)
  | .nil, _, _, h, _, e => by cases e; exact h
  | .cons g gs, s, t, h, sat, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 (show (take s g).bind (pass gs) = some t from e)
    exact pass_ok ho gs (take_ok ho h sat.1 e1) sat.2 e2

theorem grow_ok {V : List (Wire × Nat)} (ho : o ≤ word) {gs : Gates} (sat : gatesSat i o w gs) : ∀ (n : Nat) {s t : Found},
    Good i o w s.1 (run s.2 V) → grow gs n s = some t → Good i o w t.1 (run t.2 V)
  | 0, _, _, h, e => by cases e; exact h
  | n + 1, s, t, h, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 (show (pass gs s).bind (grow gs n) = some t from e)
    exact grow_ok ho sat n (pass_ok ho gs h sat e1) e2

/-- The gates hold of the values found, since they read no other wire. -/
theorem gates_same {K : List (Wire × Bounds)} {V : List (Wire × Nat)} (h : Good i o w K V) : ∀ gs : Gates, allKnown K gs = true →
    gatesSat i o w gs → gatesSat i o (fun k => value V (.wit k)) gs := by
  have one : ∀ x : Wire, (known K x).isSome = true → wireVal i o (fun k => value V (.wit k)) x = wireVal i o w x := by
    intro x hx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hx
    cases x with
    | wit k => exact (h.known_ok hb).1
    | _ => rfl
  intro gs
  induction gs with
  | nil => exact fun _ _ => trivial
  | cons g gs ih =>
    intro hk sat
    simp only [allKnown, Bool.and_eq_true] at hk
    refine ⟨?_, ih hk.2 sat.2⟩
    have s := sat.1
    cases g with
    | add a b c =>
      simp only [knownGate, Bool.and_eq_true] at hk
      show add (wireVal _ _ _ a) (wireVal _ _ _ b) = wireVal _ _ _ c
      rw [one a hk.1.1, one b hk.1.2.1, one c hk.1.2.2]; exact s
    | mul a b c =>
      simp only [knownGate, Bool.and_eq_true] at hk
      show mul (wireVal _ _ _ a) (wireVal _ _ _ b) = wireVal _ _ _ c
      rw [one a hk.1.1, one b hk.1.2.1, one c hk.1.2.2]; exact s

theorem plan_ok {rows : Nat} {gs : Gates} {P : List Fill} (e : plan rows gs = some P) {V : List (Wire × Nat)} (h : Good i o w (start rows) V)
    (ho : o ≤ word) (sat : gatesSat i o w gs) :
    value (run P V) .out = o ∧ gatesSat i o (fun k => value (run P V) (.wit k)) gs ∧ ∀ k, value (run P V) (.wit k) ≤ word := by
  unfold plan at e
  split at e
  · next s hs =>
    split at e
    · next c =>
      cases e
      rw [Bool.and_eq_true] at c
      have g := grow_ok (V := V) ho sat _ h hs
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 c.1
      exact ⟨(g.known_ok hb).1, gates_same g gs c.2 sat, g.value_small⟩
    · cases e
  · cases e

theorem rises_ok : ∀ gs : Gates, rises gs = true → gatesSat i o w gs → i ≤ o
  | .nil, h, _ => by cases h
  | .cons g gs, h, sat => by
    unfold rises at h
    split at h
    · cases h
    · next x _ q => cases q; have s : add i (wireVal i o w x) = o := sat.1; rw [add_eq] at s; omega
    · next x _ _ q => cases q; have s : add (wireVal i o w x) i = o := sat.1; rw [add_eq] at s; omega
    · next q => cases q; exact rises_ok gs h sat.2

theorem start_one (hi : i ≤ word) (ho : o ≤ word) : Good i o w [(.inp, (0, word)), (.out, (0, word))] [(.inp, i), (.out, o)] := by
  constructor
  · intro x b e
    simp only [get] at e ⊢
    split at e
    · next q => cases e; subst q; exact ⟨rfl, Nat.zero_le _, hi⟩
    · split at e
      · next q => cases e; subst q; exact ⟨rfl, Nat.zero_le _, ho⟩
      · cases e
  · intro x v e
    simp only [get] at e
    split at e
    · cases e; exact hi
    · split at e
      · cases e; exact ho
      · cases e

theorem start_more (hi : i ≤ word) : Good i o w [(.inp, (0, word))] [(.inp, i)] := by
  constructor
  · intro x b e
    simp only [get] at e ⊢
    split at e
    · next q => cases e; subst q; exact ⟨rfl, Nat.zero_le _, hi⟩
    · cases e
  · intro x v e
    simp only [get] at e
    split at e
    · cases e; exact hi
    · cases e

end Row

theorem rows_ok {rows : Nat} (many : rows ≠ 1) {gs : Gates} {P : List Fill} (e : plan rows gs = some P) (up : rises gs = true) {i : Nat}
    {w : Nat → Nat → Nat} : ∀ (k b : Nat), rowsSat gs w k i b → b ≤ word →
      pins P i k = b ∧ rowsSat gs (fun j n => value (run P [(.inp, pins P i j)]) (.wit n)) k i b ∧
        ∀ j n, j < k → value (run P [(.inp, pins P i j)]) (.wit n) ≤ word
  | 0, _, h, _ => ⟨h, h, fun _ _ l => absurd l (Nat.not_lt_zero _)⟩
  | k + 1, b, h, hb => by
    obtain ⟨m, before, sat⟩ := h
    have mb := rises_ok gs up sat
    obtain ⟨p, r, s⟩ := rows_ok many e up k m before (Nat.le_trans mb hb)
    have g : Good m b (w k) (start rows) [(.inp, pins P i k)] := by
      rw [p, show start rows = [(.inp, (0, word))] from ite_eq_right many]; exact start_more (Nat.le_trans mb hb)
    obtain ⟨u, v, x⟩ := plan_ok e g hb sat
    refine ⟨u, ⟨m, r, v⟩, fun j n l => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact s j n l
    · exact x n

/-- **The private wires of a direct circuit follow from the counts.** Whatever wires show an update between two words, `wires` finds some that do,
and each of them is a word. -/
theorem direct_wires {vk : CircuitDesc} {i o : Nat} (d : direct vk = true) (hi : i < 2 ^ 64) (ho : o < 2 ^ 64) (a : Accepts vk i o) :
    CircuitSat vk i o (wires vk i o) ∧ ∀ j k, j < rowsOf vk → wires vk i o j k < 2 ^ 64 := by
  obtain ⟨rows, gs⟩ := vk
  obtain ⟨w, sat⟩ := a
  have hi : i ≤ word := Nat.le_sub_one_of_lt hi
  have ho : o ≤ word := Nat.le_sub_one_of_lt ho
  have lt : ∀ n, n ≤ word → n < 2 ^ 64 := fun n h => Nat.lt_of_le_of_lt h (by decide)
  simp only [direct, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at d
  rcases d with rfl | ⟨how, some_⟩
  · exact ⟨sat, fun _ _ l => absurd l (Nat.not_lt_zero _)⟩
  obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 some_
  by_cases one : rows = 1
  · subst one
    obtain ⟨m, before, sat⟩ := sat
    have before : i = m := before
    subst before
    obtain ⟨_, v, x⟩ := plan_ok (V := [(.inp, i), (.out, o)]) e (start_one hi ho) ho sat
    have eq : wires (.mk 1 gs) i o = fun _ k => value (run P [(.inp, i), (.out, o)]) (.wit k) := by
      funext j k; simp [wires, e, startV]
    rw [eq]
    exact ⟨⟨i, rfl, v⟩, fun j k _ => lt _ (x k)⟩
  · obtain ⟨_, v, x⟩ := rows_ok one e (how.resolve_left one) rows o sat ho
    have eq : wires (.mk rows gs) i o = fun j k => value (run P [(.inp, pins P i j)]) (.wit k) := by
      funext j k; simp [wires, e, startV, one]
    rw [eq]
    exact ⟨v, fun j k l => lt _ (x j k l)⟩

/-- **Whether a direct circuit accepts an update is seen by one evaluation of its gates.** -/
theorem accepts_iff_wires {vk : CircuitDesc} {i o : Nat} (d : direct vk = true) (hi : i < 2 ^ 64) (ho : o < 2 ^ 64) :
    Accepts vk i o ↔ CircuitSat vk i o (wires vk i o) :=
  ⟨fun a => (direct_wires d hi ho a).1, fun s => ⟨_, s⟩⟩

/-! ## A certificate of `Ratchets` does not give the wires -/

/-- Four payments of 5: `1 * 5 = w0`, `input + w0 = output`. -/
def fourPays : CircuitDesc := .mk 4 (.cons (.mul (.lit 1) (.lit 5) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil))

/-- One payment of 20, and two numbers of at least two whose product is `n`. -/
def lockedPay (n : Nat) : CircuitDesc :=
  .mk 1 (.cons (.mul (.lit 1) (.lit 20) (.wit 0)) (.cons (.add .inp (.wit 0) .out)
    (.cons (.add (.wit 1) (.lit 2) (.wit 3)) (.cons (.add (.wit 2) (.lit 2) (.wit 4)) (.cons (.mul (.wit 3) (.wit 4) (.lit n)) .nil)))))

theorem fourPays_accepts (i o : Nat) : Accepts fourPays i o ↔ o = i + 20 := by
  constructor
  · rintro ⟨w, a, ⟨b, ⟨c, ⟨d, e, s1, s2, _⟩, t1, t2, _⟩, u1, u2, _⟩, v1, v2, _⟩
    have e : i = d := e
    have s1 : mul 1 5 = w 0 0 := s1
    have t1 : mul 1 5 = w 1 0 := t1
    have u1 : mul 1 5 = w 2 0 := u1
    have v1 : mul 1 5 = w 3 0 := v1
    have s2 : add d (w 0 0) = c := s2
    have t2 : add c (w 1 0) = b := t2
    have u2 : add b (w 2 0) = a := u2
    have v2 : add a (w 3 0) = o := v2
    rw [mul_eq] at s1 t1 u1 v1
    rw [add_eq] at s2 t2 u2 v2
    omega
  · rintro rfl
    refine ⟨fun _ _ => 5, i + 15, ⟨i + 10, ⟨i + 5, ⟨i, rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact ⟨mul_eq 1 5, add_eq _ 5, trivial⟩

theorem lockedPay_accepts {n x y : Nat} (hf : (x + 2) * (y + 2) = n) (i o : Nat) : Accepts (lockedPay n) i o ↔ o = i + 20 := by
  constructor
  · rintro ⟨w, a, e, s1, s2, _⟩
    have e : i = a := e
    have s1 : mul 1 20 = w 0 0 := s1
    have s2 : add a (w 0 0) = o := s2
    rw [mul_eq] at s1
    rw [add_eq] at s2
    omega
  · rintro rfl
    refine ⟨fun _ k => match k with | 0 => 20 | 1 => x | 2 => y | 3 => x + 2 | _ => y + 2, i, rfl, mul_eq 1 20, add_eq _ 20, add_eq x 2, add_eq y 2, ?_, trivial⟩
    exact (mul_eq (x + 2) (y + 2)).trans hf

/-- **A certificate of an improvement is there for a circuit that nobody but its author can use**: whenever `n` has two factors. -/
theorem locked_ratchets {n x y : Nat} (hf : (x + 2) * (y + 2) = n) : Ratchets (.mk fourPays (lockedPay n)) := by
  rw [ratchets_iff]
  refine ⟨fun i o => (fourPays_accepts i o).trans (lockedPay_accepts hf i o).symm, ?_, ?_, ?_⟩
  · show 8 < 12; decide
  · show 5 ≤ 8; decide
  · show 8 ≤ 8; decide

/-- Whoever has the wires of one payment has two factors of `n`. -/
theorem locked_wires_factor {n i o : Nat} {w : Nat → Nat → Nat} (h : CircuitSat (lockedPay n) i o w) :
    (w 0 1 + 2) * (w 0 2 + 2) = n := by
  obtain ⟨_, _, _, _, a, b, c, _⟩ := h
  have a : add (w 0 1) 2 = w 0 3 := a
  have b : add (w 0 2) 2 = w 0 4 := b
  have c : mul (w 0 3) (w 0 4) = n := c
  rw [← a, ← b, add_eq, add_eq, mul_eq] at c
  exact c

/-- It is not direct, whatever `n` is. -/
theorem locked_not_direct (n : Nat) : direct (lockedPay n) = false := by
  have h : plan 1 (.cons (.mul (.lit 1) (.lit 20) (.wit 0)) (.cons (.add .inp (.wit 0) .out)
      (.cons (.add (.wit 1) (.lit 2) (.wit 3)) (.cons (.add (.wit 2) (.lit 2) (.wit 4)) (.cons (.mul (.wit 3) (.wit 4) (.lit n)) .nil))))) = none := rfl
  simp only [direct, lockedPay, h]; rfl

/-- `2 ^ 63 * 4 = w0`: a number and no word. -/
theorem past_words_not_direct : direct (.mk 1 (.cons (.mul (.lit (2 ^ 63)) (.lit 4) (.wit 0)) .nil)) = false := by decide +kernel

theorem fourPays_direct : direct fourPays = true := by decide +kernel

/-! The cases of the test of `is_direct`, in its order. -/

section Cases

local notation "w0" => Wire.wit 0
local notation "w1" => Wire.wit 1
local notation "i" => Wire.inp
local notation "o" => Wire.out
local notation "n" => Wire.lit
local notation "[" a "]g" => Gates.cons a Gates.nil
local notation "[" a "; " b "]g" => Gates.cons a (Gates.cons b Gates.nil)

#guard direct (.mk 1 [.mul (n 1000000) (n 5) w0; .add i w0 o]g)
#guard direct (.mk (2 ^ 20) [.mul (n 1000000) (n 5) w0; .add i w0 o]g)
#guard direct (.mk 1 [.add i w0 o; .add w0 w1 (n 9)]g)
#guard !direct (.mk 2 [.add i w0 o; .add w0 w1 (n 9)]g)
#guard !direct (.mk 1 [.mul w0 w1 (n 6)]g)
#guard !direct (.mk 1 [.add w0 w0 (n 6)]g)
#guard !direct (.mk 1 [.mul w0 (n 0) (n 0)]g)
#guard !direct (.mk 1 [.mul (n (2 ^ 63)) (n 4) w0]g)
#guard !direct (.mk 1 [.add i (n (2 ^ 64 - 1)) w0]g)
#guard !direct (.mk 1 [.add w0 (n 3) (n 1)]g)
#guard !direct (.mk 1 [.mul (n 3) w0 (n 1); .mul w0 w1 (n 1)]g)
#guard !direct (.mk 2 [.mul i (n 3) o]g)

end Cases

#assert_std_axioms direct_wires accepts_iff_wires locked_ratchets locked_wires_factor locked_not_direct past_words_not_direct fourPays_direct

end PanZk.ZkLean.DirectCircuit
