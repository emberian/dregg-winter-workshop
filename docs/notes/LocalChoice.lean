/-!
Run `lean +v4.37.0-rc2 -j2 docs/notes/LocalChoice.lean`.

An owner can authorize any ONE of several complete routes. Each route
already includes all legs needed for balance. A conflict can represent
spending the same permit in two different bundles. Given the choices made
so far, is an unserved owner still guaranteed a route?

Give the owner a list of persistent fallback routes and cap the number
each OTHER owner can block in a single choice. Bound every choice they
could make before our deadline, including future arrivals. The caps may
concern different fallback lists for different owners. The proof even
allows mutually incompatible rival choices. Checking that each owner uses
only one authority and that new contenders respect the bound belongs to
admission and settlement. No clock progress, search, privacy, optimality
or equality of the actual choices is implied.
-/
namespace LocalChoice
set_option autoImplicit false
variable {I R : Type}

-- Repeating a fallback gives it integer weight, including in the caps.
def hits (menu : List R) (p : R → Bool) := (menu.filter p).length

private theorem subadditive (menu : List R) (p q : R → Bool) :
    hits menu (fun e => p e || q e) ≤ hits menu p + hits menu q := by
  induction menu with
  | nil => simp [hits]
  | cons a tail ih =>
    unfold hits at *
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

abbrev Play (I R : Type) := I → Option R

def blocked (clash : R → R → Bool) (play : Play I R) (j : I) (e : R) : Bool :=
  (play j).any (clash e)

def Covers (clash : R → R → Bool) (menu : List R) (allow : I → R → Prop)
    (cap : I → Nat) : Prop :=
  ∀ j f, allow j f → hits menu (fun e => clash e f) ≤ cap j

def Permitted (allow : I → R → Prop) (play : Play I R) : Prop :=
  ∀ j f, play j = some f → allow j f

theorem damage (clash : R → R → Bool) (menu : List R) (allow : I → R → Prop)
    (cap : I → Nat) (bounds : Covers clash menu allow cap)
    (play : Play I R) (ok : Permitted allow play) (rivals : List I) :
    hits menu (fun e => rivals.any (fun j => blocked clash play j e)) ≤
      (rivals.map cap).sum := by
  induction rivals with
  | nil => simp [hits]
  | cons a rest ih =>
    have head : hits menu (blocked clash play a) ≤ cap a := by
      unfold blocked
      cases ha : play a with
      | none =>
        have empty : menu.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
        simp [hits, empty]
      | some f => simpa using bounds a f (ok a f ha)
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (subadditive menu _ _) (Nat.add_le_add head ih)

theorem survives (clash : R → R → Bool) (menu : List R) (allow : I → R → Prop)
    (cap : I → Nat) (bounds : Covers clash menu allow cap)
    (play : Play I R) (ok : Permitted allow play) (rivals : List I)
    (room : (rivals.map cap).sum < menu.length) :
    ∃ e ∈ menu, ∀ j ∈ rivals, blocked clash play j e = false := by
  have lt := Nat.lt_of_le_of_lt (damage clash menu allow cap bounds play ok rivals) room
  apply Classical.byContradiction
  intro none
  have all : menu.filter (fun e => rivals.any (fun j => blocked clash play j e)) = menu := by
    apply List.filter_eq_self.mpr
    intro e he
    cases hb : rivals.any (fun j => blocked clash play j e) with
    | true => rfl
    | false => exact False.elim (none ⟨e, he, by simpa using List.any_eq_false.mp hb⟩)
  simp [hits, all] at lt

-- This conclusion is independent of which compatible settlement was chosen.
-- A maximal settlement cannot leave any certified owner unserved.
theorem coverage (clash : R → R → Bool) (allow : I → R → Prop)
    (menu : I → List R) (rivals : I → List I) (cap : I → I → Nat)
    (valid : ∀ i e, e ∈ menu i → allow i e)
    (bounds : ∀ i, Covers clash (menu i) allow (cap i))
    (room : ∀ i, ((rivals i).map (cap i)).sum < (menu i).length)
    (play : Play I R) (ok : Permitted allow play)
    (maximal : ∀ i, play i = none → ∀ e, allow i e →
      ∃ j ∈ rivals i, blocked clash play j e = true) :
    ∀ i, play i ≠ none := by
  intro i idle
  obtain ⟨e, he, free⟩ := survives clash (menu i) allow (cap i) (bounds i)
    play ok (rivals i) (room i)
  obtain ⟨j, hj, taken⟩ := maximal i idle e (valid i e he)
  simp [free j hj] at taken

namespace SharedPermit

-- Two customers choose from 0,1,3. The third has 2 or 3. All three can
-- race for permit 3. Checking only the third customer's whole menu
-- fails the strict inequality (two rivals, two routes). The smaller
-- fallback list [2] has zero exposure to either rival.
abbrev Owner := Fin 3
abbrev Permit := Fin 4
def clash (e f : Permit) : Bool := e == f
def choices (i : Owner) : List Permit := if i = 2 then [2,3] else [0,1,3]
def fallback (i : Owner) : List Permit := if i = 2 then [2] else choices i
def rivals (i : Owner) := (List.finRange 3).filter (· != i)
def cap (i j : Owner) : Nat := if i = 2 && j != 2 then 0 else 1
def allow (i : Owner) (e : Permit) := e ∈ choices i

theorem all_served (play : Play Owner Permit) (ok : Permitted allow play)
    (maximal : ∀ i, play i = none → ∀ e, allow i e →
      ∃ j ∈ rivals i, blocked clash play j e = true) :
    ∀ i, play i ≠ none := by
  apply coverage clash allow fallback rivals cap _ _ _ play ok maximal
  · unfold allow
    decide
  · unfold Covers allow
    decide
  · decide

end SharedPermit
end LocalChoice
