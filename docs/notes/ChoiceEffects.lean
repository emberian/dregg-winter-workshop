/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/ChoiceEffects.lean.

Can a lottery move before a participant's decision? A policy chooses a bit
from its view V, which can include the decision site and the entire history.
Fix any private coins of the participant. The lottery uses fresh, uniform
indices into a list, possibly with repetitions. Pad to a common positive
length before comparing laws. Zero length has only empty bag semantics.

The proposed rewrite keeps both the draw and the action available to the
continuation. A policy sees only the supplied view. Any other state needed
later must be part of the outcome, including a seed if reused. The result
concerns one exchange law. The choice of views, implementation of randomness
and any compiler or security guarantees are outside the model.
-/
namespace ChoiceEffects

variable {V A B : Type} {n m : Nat}

abbrev Law (A : Type) (n : Nat) := {xs : List A // xs.length = n}
abbrev Op (V A : Type) (n : Nat) := (V → Bool) → Law A n

def Same (p q : Op V A n) : Prop := ∀ π, (p π).val.Perm (q π).val

private theorem length_bind (xs : List A) (f : A → Law B m) :
    (xs.flatMap fun x => (f x).val).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, (f x).property, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The next step may use the entire outcome, including hidden state, to
compute the next view. Each branch gets the same number of fresh indices. -/
def bind (p : Op V A n) (k : A → Op V B m) : Op V B (n * m) := fun π =>
  ⟨(p π).val.flatMap (fun x => (k x π).val), by
    rw [length_bind _ (fun x => k x π), (p π).property]⟩

/-- Rewrites compose on both sides of a decision, even with adaptive
continuations. In particular every final event has equal multiplicity. -/
theorem Same.bind {p q : Op V A n} {f g : A → Op V B m}
    (hp : Same p q) (hk : ∀ x, Same (f x) (g x)) :
    Same (bind p f) (bind q g) := by
  intro π
  apply ((hp π).flatMap_right (fun x => (f x π).val)).trans
  change ((q π).val.flatMap _).Perm ((q π).val.flatMap (fun x => (g x π).val))
  induction (q π).val with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (hk x π).append ih

variable (prior : V) (seen : A → V) (terms : Bool → Law A n) (draw : Law A n)

/-- Choose under the old view. The action can affect the lottery. -/
def actFirst : Op V (A × Bool) n := fun π =>
  let b := π prior
  ⟨(terms b).val.map (fun x => (x, b)), by rw [List.length_map, (terms b).property]⟩

/-- Draw under proposed fixed terms. The action can depend on disclosure. -/
def drawFirst : Op V (A × Bool) n := fun π =>
  ⟨draw.val.map (fun x => (x, π (seen x))), by rw [List.length_map, draw.property]⟩

def transform (f : A → B) (p : Op V A n) : Op V B n := fun π =>
  ⟨(p π).val.map f, by rw [List.length_map, (p π).property]⟩

def indices (n : Nat) : Law (Fin n) n := ⟨List.finRange n, List.length_finRange⟩

def resolve (p : Fin n × Bool) : A × Bool :=
  ((terms p.2).val[p.1.val]'(by rw [(terms p.2).property]; exact p.1.isLt), p.2)

/-- A fresh, hidden index can always move earlier if the lottery is
resolved under the terms of the eventual action. This works even when
moving the outcome itself would change the law. -/
theorem hoist_seed :
    Same (actFirst prior terms)
      (transform (resolve terms) (drawFirst (fun _ => prior) (indices n))) := by
  intro π
  apply List.Perm.of_eq
  apply List.ext_getElem
  · simp [actFirst, transform, drawFirst, indices, (terms (π prior)).property]
  · intro i h₁ h₂
    simp [actFirst, transform, drawFirst, indices, resolve]

variable [DecidableEq V] [DecidableEq A]

def canSwap : Bool :=
  decide ((terms false).val.Perm draw.val) &&
  decide ((terms true).val.Perm draw.val) &&
  draw.val.all (fun x => decide (seen x = prior))

/-- Constant policies force both lottery laws. A policy that reacts to a
changed view forces the disclosure condition, even for a single rare draw.
The check never enumerates policies or tests views on impossible draws. -/
theorem canSwap_iff :
    canSwap prior seen terms draw = true ↔
      Same (actFirst prior terms) (drawFirst seen draw) := by
  simp only [canSwap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hf, ht⟩, hv⟩ π
    have h : (terms (π prior)).val.Perm draw.val := by
      cases π prior
      · exact hf
      · exact ht
    refine (h.map (fun x => (x, π prior))).trans ?_
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro x hx
    simp [hv x hx]
  · intro h
    have hm (b : Bool) : (terms b).val.Perm draw.val := by
      simpa [actFirst, drawFirst, Function.comp_def] using
        (h (fun _ => b)).map Prod.fst
    refine ⟨⟨hm false, hm true⟩, ?_⟩
    intro x hx
    let π := fun v => decide (v = prior)
    have hx' : (x, π (seen x)) ∈ (actFirst prior terms π).val := by
      apply (h π).mem_iff.mpr
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hx'
    simpa [π] using (congrArg Prod.snd eq).symm

namespace Trace

def coin : Law Bool 2 := ⟨[false, true], rfl⟩

-- A choice may swap the two seed names. A hidden draw may still move
-- before the choice, preserving every later use of the pair.
def relabel (b : Bool) : Law Bool 2 :=
  if b then ⟨[true, false], rfl⟩ else coin

theorem hidden (h : List Bool) :
    Same (actFirst h relabel) (drawFirst (fun _ => h) coin) := by
  apply (canSwap_iff ..).mp
  simp [canSwap, coin, relabel, List.Perm.swap]

-- A previous reply r supplies the initial view. If a second reply x
-- arrives before the choice, copying the latest reply now copies x.
def latest (h : List Bool) := h.headD false
def start : Op (List Bool) Bool 2 := fun _ => coin
def early := bind start (fun r => actFirst [r] (fun _ => coin))
def late := bind start (fun r => drawFirst (fun x => [x,r]) coin)

example : canSwap [false] (fun x => [x,false]) (fun _ => coin) coin = false := by
  decide

def copied (pair : Bool × Bool) := pair.1 == pair.2

theorem adaptive :
    let a := (early latest).val
    let b := (late latest).val
    (a.map Prod.fst).Perm (b.map Prod.fst) ∧
    (a.map Prod.snd).Perm (b.map Prod.snd) ∧
    a.countP copied = 2 ∧ b.countP copied = 4 := by
  decide

theorem disclosed : ¬ Same early late := by
  intro same
  have eq := (same latest).countP_eq copied
  rw [adaptive.2.2.1, adaptive.2.2.2] at eq
  contradiction

end Trace

namespace Twin

-- Compute the ticket-zero marginal directly from the squared-area
-- weights in epoch-mpc/unassigned.py. A new twin never co-wins with
-- ticket zero. It can still win with others.
abbrev Ticket := Int × Int

def weight (u v : Ticket) := (u.1 * v.2 - u.2 * v.1).natAbs ^ 2

def total : List Ticket → Nat
  | [] => 0
  | x :: xs => (xs.map (weight x)).sum + total xs

def first : Ticket := (1,0)
def others (admit : Bool) : List Ticket :=
  [(1,0), (0,1), (1,1), (1,-1)] ++ if admit then [first] else []

def wins (b : Bool) := ((others b).map (weight first)).sum
def losses (b : Bool) := total (others b)

-- Old probability 3/12, new probability 3/15. Replication pads both laws to 60.
def termsFor (b : Bool) : Law Bool 60 :=
  let k := if b then 4 else 5
  ⟨List.replicate (wins b * k) true ++ List.replicate (losses b * k) false,
    by cases b <;> decide⟩

theorem dilution :
    (∀ b x : Bool, x ∈ (termsFor b).val) ∧
    (termsFor false).val.count true = 15 ∧
    (termsFor true).val.count true = 12 := by
  decide

-- Even hiding the draw cannot save the exchange. No fixed lottery works
-- for both the decision to admit the twin and the decision to decline.
theorem no_fixed_draw (d : Law Bool 60) :
    ¬ Same (actFirst () termsFor) (drawFirst (fun _ => ()) d) := by
  intro h
  have ok := (canSwap_iff ..).mpr h
  simp only [canSwap, Bool.and_eq_true, decide_eq_true_eq] at ok
  have eq := (ok.1.1.trans ok.1.2.symm).count_eq true
  rw [dilution.2.1, dilution.2.2] at eq
  contradiction

end Twin

#print axioms Same.bind
#print axioms hoist_seed
#print axioms canSwap_iff
#print axioms Trace.hidden
#print axioms Trace.disclosed
#print axioms Twin.no_fixed_draw
end ChoiceEffects
