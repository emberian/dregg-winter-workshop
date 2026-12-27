import Dsig.Tactics.StdAxioms

/-! An ordered journal binds successful statements. Its two digest operations
are the leaf's statement hash and the binary append hash. State continuity
is a further property of a client's chosen statements. -/
namespace PanZk.Zkvm.JournalInduction

set_option autoImplicit false

inductive History (S : Type) where
  | first (statement : S)
  | append (previous : History S) (statement : S)

variable {S D : Type}

def History.count : History S → Nat
  | .first _ => 1
  | .append xs _ => xs.count + 1

theorem History.positive (xs : History S) : 0 < xs.count := by
  cases xs <;> simp [History.count]

structure Registry (S D : Type) where
  statement : S → D
  join : D → D → D
  valid : S → Prop
  accepted : Nat → D → Prop

variable (r : Registry S D)

def head : History S → D
  | .first x => r.statement x
  | .append xs x => r.join (head xs) (r.statement x)

def AllValid : History S → Prop
  | .first x => r.valid x
  | .append xs x => AllValid xs ∧ r.valid x

/-- A single accepted node must yield a valid new statement and, at
positive predecessor depth, acceptance of the *preceding* digest. This
property is intentionally local. No predecessor validity appears here. -/
def Local : Nat → D → Prop
  | 0, _ => False
  | 1, d => ∃ x, r.valid x ∧ r.statement x = d
  | n+2, d => ∃ p x, r.accepted (n+1) p ∧ r.valid x ∧ r.join p (r.statement x) = d

/-- The witnesses below need only concern the supplied history. No
global injectivity of a finite digest function is assumed. -/
inductive Failure : History S → Prop where
  | localCheck {xs} : r.accepted xs.count (head r xs) →
      ¬ Local r xs.count (head r xs) → Failure xs
  | firstCollision {x y} : x ≠ y → r.statement x = r.statement y → Failure (.first y)
  | leafCollision {xs x y} : x ≠ y → r.statement x = r.statement y → Failure (.append xs y)
  | linkCollision {xs y p q} :
      (p,q) ≠ (head r xs, r.statement y) →
      r.join p q = head r (.append xs y) → Failure (.append xs y)
  | earlier {xs y} : Failure xs → Failure (.append xs y)

/-- The count distinguishes a leaf from an append. Only the supplied
root is presumed accepted. A missing local justification or a hash
collision is retained as an explicit alternative. -/
theorem journal_sound (xs : History S) (ok : r.accepted xs.count (head r xs)) :
    AllValid r xs ∨ Failure r xs := by
  induction xs with
  | first y =>
    by_cases h : Local r (History.first y).count (head r (.first y))
    · change ∃ x, r.valid x ∧ r.statement x = r.statement y at h
      obtain ⟨x,v,e⟩ := h
      by_cases same : x = y
      · subst x
        exact Or.inl v
      · exact Or.inr (.firstCollision same e)
    · exact Or.inr (.localCheck ok h)
  | append xs y ih =>
    by_cases h : Local r (History.append xs y).count (head r (.append xs y))
    · have step : ∃ p x, r.accepted xs.count p ∧ r.valid x ∧
          r.join p (r.statement x) = head r (.append xs y) := by
        rw [History.count] at h
        generalize hc : xs.count = n at h ⊢
        cases n with
        | zero => have := xs.positive; omega
        | succ n => exact h
      obtain ⟨p,x,a,v,e⟩ := step
      by_cases same : (p,r.statement x) = (head r xs,r.statement y)
      · have hp := congrArg Prod.fst same
        have hv := congrArg Prod.snd same
        change p = head r xs at hp
        rw [hp] at a
        by_cases eq : x = y
        · subst x
          exact (ih a).imp (fun prev => And.intro prev v) Failure.earlier
        · exact Or.inr (.leafCollision eq hv)
      · exact Or.inr (.linkCollision same e)
    · exact Or.inr (.localCheck ok h)

/- Clients may select any state space and any legal transition relation,
including one with side conditions beyond equality of the boundaries. -/
variable {State : Type} (before after : S → State)
def start (before : S → State) : History S → State
  | .first x => before x
  | .append xs _ => start before xs

def finish (after : S → State) : History S → State
  | .first x | .append _ x => after x

def Continuous (before after : S → State) : History S → Prop
  | .first _ => True
  | .append xs y => Continuous before after xs ∧ finish after xs = before y

/-- Check adjacent endpoints on the caller's chosen history. The
digest alone does not say that two successive statements compose. -/
def checkBoundaries [DecidableEq State] : History S → Bool
  | .first _ => true
  | .append xs y => checkBoundaries xs && decide (finish after xs = before y)

theorem continuous_of_boundaries [DecidableEq State] (xs : History S)
    (ok : checkBoundaries before after xs = true) : Continuous before after xs := by
  induction xs with
  | first x => trivial
  | append xs y ih =>
    rw [checkBoundaries, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨ih ok.1, ok.2⟩

inductive Run (legal : State → State → Prop) : Nat → State → State → Prop where
  | first {a b} : legal a b → Run legal 1 a b
  | append {n a b c} : Run legal n a b → legal b c → Run legal (n+1) a c

theorem application_sound (legal : State → State → Prop)
    (realizes : ∀ x, r.valid x → legal (before x) (after x))
    (xs : History S) (connected : Continuous before after xs)
    (ok : r.accepted xs.count (head r xs)) :
    Run legal xs.count (start before xs) (finish after xs) ∨ Failure r xs := by
  rcases journal_sound r xs ok with valid | bad
  · left
    clear ok
    induction xs with
    | first x => exact .first (realizes x valid)
    | append xs x ih =>
      obtain ⟨c,join⟩ := connected
      have next := realizes x valid.2
      rw [← join] at next
      exact .append (ih c valid.1) next
  · exact Or.inr bad

/-- Digest acceptance and the client's endpoint scan together give a
run, retaining all of the journal's local failure cases. -/
theorem checked_application [DecidableEq State] (legal : State → State → Prop)
    (realizes : ∀ x, r.valid x → legal (before x) (after x))
    (xs : History S) (scan : checkBoundaries before after xs = true)
    (ok : r.accepted xs.count (head r xs)) :
    Run legal xs.count (start before xs) (finish after xs) ∨ Failure r xs :=
  application_sound r before after legal realizes xs (continuous_of_boundaries before after xs scan) ok

#assert_std_axioms journal_sound application_sound
#assert_std_axioms checked_application

end PanZk.Zkvm.JournalInduction
