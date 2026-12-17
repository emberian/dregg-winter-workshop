import PrefixNet

/-! Semantic contract of the packed private permission circuit, per slot.
The selected arm of each leg already incorporates its payer's earlier
legs. Publication and authentication of that selection are separate. -/
namespace PermissionCircuit
set_option autoImplicit false
open PrefixNet

variable {I : Type}
abbrev State (I : Type) := I → Bool

-- None is a refusal. Some [] is unconditional authority.
abbrev Gates (I : Type) := I → Option (List I)

def permits (p : Gates I) (x : State I) (i : I) : Bool :=
  match p i with
  | none => false
  | some deps => deps.all x

def closed (p : Gates I) (x : State I) :=
  ∀ i, x i = true → permits p x i = true

def round (p : Gates I) (x : State I) : State I :=
  fun i => x i && permits p x i

def run (p : Gates I) : Nat → State I
  | 0 => fun _ => true
  | n+1 => round p (run p n)

theorem keeps (p : Gates I) (n : Nat) (y : State I) (ok : closed p y) :
    ∀ i, y i = true → run p n i = true := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i hi
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ih i hi, ?_⟩
    have h := ok i hi
    unfold permits at h ⊢
    cases e : p i with
    | none => simp_all
    | some deps =>
      simp_all [List.all_eq_true]

def size (roster : List I) (x : State I) : Nat :=
  (roster.map (fun i => (x i).toNat)).sum

theorem falls (roster : List I) (all : ∀ i, i ∈ roster) (p : Gates I) (x : State I)
    (h : ¬ closed p x) : size roster (round p x) < size roster x := by
  obtain ⟨i, miss⟩ := Classical.not_forall.mp h
  apply strict_mass roster (fun j => (x j).toNat) (fun j => (round p x j).toNat) _ i (all i)
  · cases a : x i <;> cases b : permits p x i <;> simp_all [round]
  · intro j
    cases a : x j <;> cases b : permits p x j <;> simp [round,a,b]

theorem stable (p : Gates I) (x : State I) (h : closed p x) : round p x = x := by
  funext i
  cases e : x i with
  | false => simp [round,e]
  | true => simp [round,e,h i e]

theorem greatest (roster : List I) (all : ∀ i, i ∈ roster) (p : Gates I) :
    closed p (run p roster.length) ∧
    ∀ y, closed p y → ∀ i, y i = true → run p roster.length i = true := by
  refine ⟨?_, keeps p _⟩
  have bound : ∀ k, ¬ closed p (run p k) → size roster (run p k) + k < roster.length + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      suffices size roster (run p 0) = roster.length by omega
      clear all
      unfold size
      induction roster with
      | nil => rfl
      | cons i l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; simp [run,Nat.add_comm]
    | succ k ih =>
      intro bad
      have prev : ¬ closed p (run p k) := by
        intro yes
        apply bad
        rw [run, stable p _ yes]
        exact yes
      have decrease := falls roster all p _ prev
      have := ih prev
      rw [run]
      omega
  apply Classical.byContradiction
  intro h
  have := bound roster.length h
  have := falls roster all p _ h
  omega

/-! ## Settlement of reserved units

In every slot a leg moves one unit of its asset from its payer to its
payee. Admission debits one unit per leg and slot from the payer. After
evaluation each reserved unit is credited to the payee when the leg is
live in that slot and refunded to the payer otherwise. A party's final
balance is its opening balance, less its reservations, plus what is due
to it. -/

structure Leg (P A : Type) where
  payer : P
  payee : P
  asset : A

section Settlement
variable {P A : Type} [DecidableEq P] [DecidableEq A]

def reserved (book : I → Leg P A) (legs : List I) (slots : Nat) (q : P) (a : A) : Nat :=
  (legs.map fun i => if (book i).payer = q ∧ (book i).asset = a then slots else 0).sum

-- One entry of `xs` per slot: the legs live in that slot.
def due (book : I → Leg P A) (legs : List I) (xs : List (State I)) (q : P) (a : A) : Nat :=
  (xs.map fun x => (legs.map fun i =>
    if (book i).asset = a then
      (if (book i).payer = q then (!x i).toNat else 0) +
      (if (book i).payee = q then (x i).toNat else 0)
    else 0).sum).sum

def settle (book : I → Leg P A) (legs : List I) (xs : List (State I))
    (bal : P → A → Nat) (q : P) (a : A) : Nat :=
  bal q a - reserved book legs xs.length q a + due book legs xs q a

private theorem sum_add {β : Type} (l : List β) (f g : β → Nat) :
    (l.map fun b => f b + g b).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_zero {β : Type} (l : List β) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]

private theorem sum_comm {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map fun b => f a b).sum).sum =
      (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_zero m).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_add m (f a) _).symm

private theorem sum_absent (l : List P) (p : P) (c : Nat) (h : p ∉ l) :
    (l.map fun q => if p = q then c else 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hq : p ≠ q := fun e => h (e ▸ List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, hq, ↓reduceIte,
      ih (fun m => h (List.mem_cons_of_mem q m))]

private theorem sum_single (l : List P) (nodup : l.Nodup) (p : P) (mem : p ∈ l) (c : Nat) :
    (l.map fun q => if p = q then c else 0).sum = c := by
  induction l with
  | nil => cases mem
  | cons q l ih =>
    have ⟨out, rest⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases e : p = q
    · subst e; simp [sum_absent l p c out]
    · have m : p ∈ l := by
        cases mem with
        | head => exact absurd rfl e
        | tail _ m => exact m
      simp [e, ih rest m]

private theorem sum_const {β : Type} (l : List β) (k : Nat) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_scale {β : Type} (l : List β) (p : β → Prop) [DecidablePred p] (k : Nat) :
    (l.map fun b => if p b then k else 0).sum = k * (l.map fun b => if p b then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
    by_cases h : p b <;> simp [h]

private theorem leg_due (parties : List P) (nodup : parties.Nodup) (leg : Leg P A)
    (payer : leg.payer ∈ parties) (payee : leg.payee ∈ parties) (a : A) (live : Bool) :
    (parties.map fun q =>
      if leg.asset = a then
        (if leg.payer = q then (!live).toNat else 0) +
        (if leg.payee = q then live.toNat else 0)
      else 0).sum = if leg.asset = a then 1 else 0 := by
  by_cases h : leg.asset = a
  · simp only [h, ↓reduceIte]
    rw [sum_add, sum_single parties nodup _ payer, sum_single parties nodup _ payee]
    cases live <;> rfl
  · simp only [h, ↓reduceIte]; exact sum_zero parties

/-- Settlement conserves every asset. For every book, every opening
balance that admission accepts (each payer holds its reservations) and
every choice of live legs in every slot, the parties hold the same total
of each asset after settlement as before. Each reserved unit is counted
once, at its payee or back at its payer. `parties` lists each party once
and includes every payer and payee. -/
theorem conservation (book : I → Leg P A) (legs : List I) (xs : List (State I))
    (parties : List P) (nodup : parties.Nodup)
    (covers : ∀ i ∈ legs, (book i).payer ∈ parties ∧ (book i).payee ∈ parties)
    (bal : P → A → Nat) (funded : ∀ q a, reserved book legs xs.length q a ≤ bal q a) (a : A) :
    (parties.map fun q => settle book legs xs bal q a).sum = (parties.map fun q => bal q a).sum := by
  -- Both the reservations and the dispositions total one unit per leg of asset a and slot.
  have units : ∀ q, ∀ i ∈ legs,
      (if (book i).payer = q ∧ (book i).asset = a then xs.length else 0) =
        if (book i).payer = q then (if (book i).asset = a then xs.length else 0) else 0 := by
    intro q i _; by_cases h1 : (book i).payer = q <;> by_cases h2 : (book i).asset = a <;> simp [h1, h2]
  have res : (parties.map fun q => reserved book legs xs.length q a).sum =
      (legs.map fun i => if (book i).asset = a then xs.length else 0).sum := by
    unfold reserved
    rw [sum_comm]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [List.map_congr_left (fun q _ => units q i hi)]
    exact sum_single parties nodup _ (covers i hi).1 _
  have pay : (parties.map fun q => due book legs xs q a).sum =
      xs.length * (legs.map fun i => if (book i).asset = a then 1 else 0).sum := by
    unfold due
    rw [sum_comm]
    have slot : ∀ x : State I,
        (parties.map fun q => (legs.map fun i =>
          if (book i).asset = a then
            (if (book i).payer = q then (!x i).toNat else 0) +
            (if (book i).payee = q then (x i).toNat else 0)
          else 0).sum).sum = (legs.map fun i => if (book i).asset = a then 1 else 0).sum := by
      intro x
      rw [sum_comm]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      exact leg_due parties nodup (book i) (covers i hi).1 (covers i hi).2 a (x i)
    rw [List.map_congr_left (fun x _ => slot x)]
    exact sum_const xs _
  have scale := sum_scale legs (fun i => (book i).asset = a) xs.length
  have each : ∀ q, settle book legs xs bal q a + reserved book legs xs.length q a =
      bal q a + due book legs xs q a := by
    intro q; have := funded q a; unfold settle; omega
  have total := sum_add parties (fun q => settle book legs xs bal q a)
    (fun q => reserved book legs xs.length q a)
  rw [List.map_congr_left (fun q _ => each q), sum_add] at total
  omega

end Settlement

/-! ## The three-wallet book

Alice (0) pays Carol (2) one X and Bob (1) one X, and Bob pays Alice one Y.
At bit 0 Alice authorizes only the payment to Carol. At bit 1 she requires
Bob's payment for both of her legs. Bob's bit authorizes his leg, which
requires Alice's payment to him. Alice's second leg also requires her
first, as the circuit requires all earlier legs of a payer. X is asset 0. -/

def wallets : Fin 3 → Leg (Fin 3) (Fin 2)
  | 0 => ⟨0, 2, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | 2 => ⟨1, 0, 1⟩

def walletGates (alice bob : Bool) : Gates (Fin 3)
  | 0 => if alice then some [2] else some []
  | 1 => if alice then some [2, 0] else none
  | 2 => if bob then some [1] else none

def opening (slots : Nat) : Fin 3 → Fin 2 → Nat
  | 0, 0 => 2 * slots
  | 1, 1 => slots
  | _, _ => 0

private theorem slot_run (alice bob : Bool) :
    run (walletGates alice bob) 3 = fun i =>
      match i with
      | 0 => !alice || bob
      | _ => alice && bob := by
  funext i
  match i with
  | 0 | 1 | 2 => cases alice <;> cases bob <;> decide

private theorem split4 (ps : List (Bool × Bool)) (f : Bool → Bool → Nat) :
    (ps.map fun p => f p.1 p.2).sum =
      f true true * ps.countP (fun p => p.1 && p.2) +
      f true false * ps.countP (fun p => p.1 && !p.2) +
      f false true * ps.countP (fun p => !p.1 && p.2) +
      f false false * ps.countP (fun p => !p.1 && !p.2) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases a <;> cases b <;> simp [Nat.mul_add] <;> omega

private theorem parts (ps : List (Bool × Bool)) :
    ps.length = ps.countP (fun p => p.1 && p.2) + ps.countP (fun p => p.1 && !p.2) +
      ps.countP (fun p => !p.1 && p.2) + ps.countP (fun p => !p.1 && !p.2) ∧
    ps.countP (fun p => p.1) = ps.countP (fun p => p.1 && p.2) + ps.countP (fun p => p.1 && !p.2) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.length_cons, List.countP_cons]
    cases a <;> cases b <;> simp <;> omega

/-- The reference calculation for every pair of selector planes. Slot t
holds Alice's and Bob's bits. Opening balances are the reservations.
With s swaps and g payments to Carol, the circuit's greatest closed plan
in each slot settles Alice to (2n-g-s, s), Bob to (s, n-s) and Carol to
(g, 0). -/
theorem reference (slots : List (Bool × Bool)) :
    let n := slots.length
    let s := slots.countP fun p => p.1 && p.2
    let g := n - slots.countP (fun p => p.1) + s
    let final := settle wallets [0, 1, 2]
      (slots.map fun p => run (walletGates p.1 p.2) 3) (opening n)
    final 0 0 = 2*n - g - s ∧ final 0 1 = s ∧ final 1 0 = s ∧ final 1 1 = n - s ∧
      final 2 0 = g ∧ final 2 1 = 0 := by
  intro n s g final
  have key : ∀ q c, due wallets [0, 1, 2] (slots.map fun p => run (walletGates p.1 p.2) 3) q c =
      _ := fun q c => by
    unfold due
    simp only [List.map_map, Function.comp_def]
    exact split4 slots (fun α β => ([0, 1, 2].map fun i : Fin 3 =>
      if (wallets i).asset = c then
        (if (wallets i).payer = q then (!run (walletGates α β) 3 i).toNat else 0) +
        (if (wallets i).payee = q then (run (walletGates α β) 3 i).toNat else 0)
      else 0).sum)
  have ⟨hn, ha⟩ := parts slots
  simp only [final, settle, key, List.length_map]
  simp (config := { decide := true }) [reserved, opening, wallets, slot_run, n, g, s]
  omega

end PermissionCircuit
