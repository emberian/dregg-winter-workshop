import Hfhss.BonsaiQuadratic

/-!
# Three lockstep lanes of the grouped-energy protocol

This counts ordered independent scalar challenges, including zero. A move is
chosen from the *entire* preceding transcript, but the next error vector of
each lane depends only on its own fresh coin once the move is fixed. A private
setup, canonical integer/field encoding, correct terminal projection and lack
of leakage are protocol obligations outside this algebraic game.
-/

namespace Hfhss.EnergyGame
open Lean.Grind
open Hfhss.BonsaiQuadratic (horner roots)

noncomputable section
open Classical

variable {F : Type} [Field F]

/-- Zero-extend finite tables. A scalar discrepancy uses one nonzero slot
or, equivalently, a constant function. -/
abbrev Errors (F : Type) := Nat → F

def Bad (e : Errors F) : Prop := ∃ j, e j ≠ 0

/-- Once messages are fixed, repair requires a root of *some* nonzero
quadratic. No independence of any earlier prover messages is needed. -/
structure Move (e : Errors F) where
  step : F → Errors F
  witness : Bad e → ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ∀ r, ¬Bad (step r) → horner [a,b,c] r = 0

/-- One tensor bit. Errors are differences of claimed and actual group
energies, ordered so that this bit is the low bit. -/
def tensor (e : Errors F) : Move e where
  step r j := e (2*j) + r*r*e (2*j+1)
  witness := by
    rintro ⟨k,h⟩
    let j := k/2
    refine ⟨e (2*j), 0, e (2*j+1), ?_, ?_⟩
    · have split : k = 2*j ∨ k = 2*j+1 := by unfold j; omega
      rcases split with he | he
      · exact Or.inl (he ▸ h)
      · exact Or.inr (Or.inr (he ▸ h))
    · intro r hz
      have h0 : e (2*j) + r*r*e (2*j+1) = 0 :=
        Classical.byContradiction (fun hn => hz ⟨j, hn⟩)
      simp only [horner]
      grind

/-- c,d are discrepancies of the two sent coefficients from the true
cross product and squared odd norm. A false incoming scalar cannot yield
a polynomial identically zero, regardless of the two choices. -/
def scalar (e c d : F) : Move (fun _ => e) where
  step r _ := e + 2*r*c + (r*r-1)*d
  witness := by
    rintro ⟨_,hne⟩
    refine ⟨e-d, 2*c, d, ?_, ?_⟩
    · by_cases hd : d = 0
      · left; grind
      · exact Or.inr (Or.inr hd)
    · intro r hz
      have h0 : e + 2*r*c + (r*r-1)*d = 0 :=
        Classical.byContradiction (fun hn => hz ⟨0,hn⟩)
      simp only [horner]
      grind

theorem repairs {e : Errors F} (m : Move e) (bad : Bad e)
    (coins : List F) (nd : coins.Nodup) :
    (coins.filter (fun r => decide (¬Bad (m.step r)))).length ≤ 2 := by
  obtain ⟨a,b,c,nz,h⟩ := m.witness bad
  have nonzero : ∃ v ∈ [a,b,c], v ≠ 0 := by
    rcases nz with ha | hb | hc
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
    · exact ⟨c, by simp, hc⟩
  have lt := roots _ (coins.filter (fun r => decide (¬Bad (m.step r)))) nonzero
    (List.Nodup.sublist List.filter_sublist nd)
    (fun r hr => h r (of_decide_eq_true (List.mem_filter.mp hr).2))
  exact Nat.le_of_lt_succ lt

private def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem factor {α : Type} (xs : List α) (f : α → Nat) (d : Nat) :
    total xs (fun x => f x * d) = total xs f * d := by
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at *
    rw [ih]

private theorem factor' {α : Type} (xs : List α) (f : α → Nat) (d : Nat) :
    total xs (fun x => d * f x) = d * total xs f := by
  simp only [Nat.mul_comm d]
  exact factor xs f d

private theorem mono {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.add_le_add (h a) ih

def cap (N n : Nat) (e : Errors F) : Nat :=
  if Bad e then N^n - (N-2)^n else N^n

private theorem splitCount {e : Errors F} (m : Move e) (xs : List F) (N n : Nat) :
    total xs (fun x => cap N n (m.step x)) =
    xs.length * (N^n - (N-2)^n) +
    (xs.filter (fun r => decide (¬Bad (m.step r)))).length * (N-2)^n := by
  have le := Nat.pow_le_pow_left (show N-2 ≤ N by omega) n
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, List.length_cons, Nat.succ_mul, List.filter_cons]
    by_cases h : Bad (m.step a)
    · simp only [cap, h, ite_true, _root_.not_true, decide_false, Bool.false_eq_true, ite_false]
      omega
    · simp only [cap, h, ite_false, not_false_eq_true, decide_true, ite_true,
        List.length_cons, Nat.succ_mul]
      omega

/-- One remaining nonzero error can be repaired on at most two of N fresh coins.
Giving every already-correct lane free success on its suffix only helps. -/
theorem one {e : Errors F} (m : Move e) (xs : List F) (nd : xs.Nodup)
    (size : 2 ≤ xs.length) (n : Nat) :
    total xs (fun x => cap xs.length n (m.step x)) ≤ cap xs.length (n+1) e := by
  rw [splitCount,cap]
  have le := Nat.pow_le_pow_left (show xs.length - 2 ≤ xs.length by omega) n
  have hs := Nat.mul_le_mul_left xs.length le
  rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_sub_left_distrib, Nat.sub_mul]
  split
  · rename_i h
    have hr := Nat.mul_le_mul_right ((xs.length-2)^n) (repairs m h xs nd)
    have hm := Nat.mul_le_mul_right ((xs.length-2)^n) size
    omega
  · have hf := List.length_filter_le (fun r => decide (¬Bad (m.step r))) xs
    have hh := Nat.mul_le_mul_right ((xs.length-2)^n) hf
    omega

abbrev Lanes (F : Type) := Errors F × Errors F × Errors F
abbrev History (F : Type) := List (F × F × F)
abbrev Strategy (F : Type) [Field F] :=
  History F → (e : Lanes F) → Move e.1 × Move e.2.1 × Move e.2.2

/-- Each response triple can depend on all previous coins of all three
lanes. The new coin tuple is sampled *after* this triple is fixed. -/
def wins (xs : List F) (s : Strategy F) : Nat → History F → Lanes F → Nat
  | 0, _, e =>
    if ¬Bad e.1 ∧ ¬Bad e.2.1 ∧ ¬Bad e.2.2 then 1 else 0
  | n+1, h, e =>
    let m := s h e
    total xs fun a => total xs fun b => total xs fun c =>
      wins xs s n ((a,b,c) :: h) (m.1.step a, m.2.1.step b, m.2.2.step c)

theorem product (xs : List F) (nd : xs.Nodup) (size : 2 ≤ xs.length)
    (s : Strategy F) (n : Nat) (h : History F) (e : Lanes F) :
    wins xs s n h e ≤
    (cap xs.length n e.1 * cap xs.length n e.2.1) * cap xs.length n e.2.2 := by
  induction n generalizing h e with
  | zero =>
    rw [wins]
    split
    · rename_i pass
      simp [cap,pass.1,pass.2.1,pass.2.2]
    · exact Nat.zero_le _
  | succ n ih =>
    let m := s h e
    let U := fun a => cap xs.length n (m.1.step a)
    let V := fun b => cap xs.length n (m.2.1.step b)
    let W := fun c => cap xs.length n (m.2.2.step c)
    rw [wins]
    calc
      _ ≤ total xs (fun a => total xs (fun b => total xs (fun c => U a * V b * W c))) :=
        mono xs fun _ => mono xs fun _ => mono xs fun _ => ih _ _
      _ = total xs U * total xs V * total xs W := by
        simp only [factor', factor]
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (one m.1 xs nd size n) (one m.2.1 xs nd size n))
        (one m.2.2 xs nd size n)

theorem triple (xs : List F) (nd : xs.Nodup) (size : 2 ≤ xs.length)
    (s : Strategy F) (n : Nat) {e : Errors F} (bad : Bad e) :
    wins xs s n [] (e,e,e) ≤ (xs.length^n - (xs.length - 2)^n)^3 := by
  have h := product xs nd size s n [] (e,e,e)
  simpa only [cap,bad,ite_true,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using h

def p61 : Nat := 2^61-1

theorem energy (xs : List F) (nd : xs.Nodup) (size : xs.length = p61)
    (s : Strategy F) {e : Errors F} (bad : Bad e) :
    wins xs s 45 [] (e,e,e) * 2^163 < p61^(45*3) := by
  have h := triple xs nd (by rw [size]; decide) s 45 bad
  rw [size] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide +kernel)

/-! Instantiate the abstract game on the same tensor and scalar error updates.
    e is zero outside 2^20 entries. The first twenty coins pair the low
    index bits, thirteen group bits first and seven row bits last. -/

def fold (e : Errors F) (c d : F) : Move e where
  step r j := if j = 0 then e 0 + 2*r*c + (r*r-1)*d else e j
  witness := by
    intro bad
    by_cases h : e 0 ≠ 0
    · obtain ⟨a,b,u,ne,root⟩ := (scalar (e 0) c d).witness ⟨0,h⟩
      refine ⟨a,b,u,ne,?_⟩
      intro r hz
      apply root
      rintro ⟨_,nz⟩
      exact hz ⟨0,by simpa only [ite_true, scalar] using nz⟩
    · obtain ⟨i,hi⟩ := bad
      have hn : i ≠ 0 := fun e0 => h (e0 ▸ hi)
      refine ⟨e i,0,0,Or.inl hi,?_⟩
      exact fun _ hz => False.elim (hz ⟨i,by simpa only [hn,ite_false] using hi⟩)

abbrev Responses (F : Type) := History F → Lanes F → (F × F) × (F × F) × (F × F)

def transition (n : Nat) (e : Errors F) (msg : F × F) : Move e :=
  if n < 20 then tensor e else fold e msg.1 msg.2

def schedule (answer : Responses F) : Strategy F := fun h e =>
  let m := answer h e
  (transition h.length e.1 m.1, transition h.length e.2.1 m.2.1,
   transition h.length e.2.2 m.2.2)

def scalarWins (xs : List F) (answer : Responses F) : Nat → History F → Lanes F → Nat
  | 0, _, e => if e.1 0 = 0 ∧ e.2.1 0 = 0 ∧ e.2.2 0 = 0 then 1 else 0
  | n+1, h, e =>
    let m := schedule answer h e
    total xs fun a => total xs fun b => total xs fun c =>
      scalarWins xs answer n ((a,b,c)::h) (m.1.step a, m.2.1.step b, m.2.2.step c)

def Supported (n : Nat) (e : Errors F) := ∀ j, 2^(20-n) ≤ j → e j = 0

theorem next (n : Nat) {e : Errors F} (support : Supported n e)
    (msg : F × F) (r : F) : Supported (n+1) ((transition n e msg).step r) := by
  intro j hj
  by_cases h : n < 20
  · have pow : 2^(20-n) = 2^(20-(n+1))*2 := by
      rw [show 20-n = (20-(n+1))+1 by omega,Nat.pow_succ]
    have h1 := support (2*j) (by omega)
    have h2 := support (2*j+1) (by omega)
    simp only [transition,h,ite_true,tensor,h1,h2]
    grind
  · have exp : 20-n = 0 := by omega
    have ex : 20-(n+1) = 0 := by omega
    rw [ex,Nat.pow_zero] at hj
    have nz : j ≠ 0 := by omega
    simp only [transition,h,ite_false,fold,nz]
    exact support j (by rw [exp,Nat.pow_zero]; exact hj)

private theorem atEnd (n : Nat) (hn : n = 45) {e : Errors F} (support : Supported n e) :
    e 0 = 0 ↔ ¬Bad e := by
  constructor
  · rintro eq ⟨i,hi⟩
    apply hi
    by_cases same : i = 0
    · exact same ▸ eq
    · apply support
      rw [hn]
      simp
      omega
  · exact fun ok => Classical.byContradiction (fun ne => ok ⟨0,ne⟩)

theorem agree (xs : List F) (answer : Responses F) (n : Nat) (h : History F)
    (e : Lanes F) (hn : h.length + n = 45) (a : Supported h.length e.1)
    (b : Supported h.length e.2.1) (c : Supported h.length e.2.2) :
    scalarWins xs answer n h e = wins xs (schedule answer) n h e := by
  induction n generalizing h e with
  | zero =>
    simp only [scalarWins,wins,atEnd h.length hn a, atEnd h.length hn b, atEnd h.length hn c]
  | succ n ih =>
    rw [scalarWins,wins]
    apply congrArg (total xs)
    funext x
    apply congrArg (total xs)
    funext y
    apply congrArg (total xs)
    funext z
    exact ih _ _ (by simp; omega) (next _ a _ x) (next _ b _ y) (next _ c _ z)

/-- A false initial table shared by all lanes. Only the final three scalar
errors have to vanish, even for a strategy linking all earlier transcripts. -/
theorem lockstep (xs : List F) (nd : xs.Nodup) (size : xs.length = p61)
    (answer : Responses F) {e : Errors F} (bad : Bad e) (pad : Supported 0 e) :
    scalarWins xs answer 45 [] (e,e,e) * 2^163 < p61^(45*3) := by
  rw [agree xs answer 45 [] (e,e,e) rfl pad pad pad]
  exact energy xs nd size (schedule answer) bad

#print axioms lockstep
end
end Hfhss.EnergyGame
