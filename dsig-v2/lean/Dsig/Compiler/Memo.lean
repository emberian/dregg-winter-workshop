-- SPDX-License-Identifier: AGPL-3.0-or-later

/-!
# `Dsig.Compiler.Memo`: tables that the kernel can compute

`Std.HashMap` mixes its hashes with a function that is opaque to the kernel, so nothing that looks a key up in one can be
settled by `decide +kernel`. `Tab` is a binary tree over the low bits of a number, and `Memo` puts keys into it by a code
that the caller chooses, those of one place in a list. A lookup reads the key itself, so nothing is asked of the code.
-/

namespace Dsig.Compiler

set_option autoImplicit false

/-- `f n`, with `n` computed first. The kernel reduces an argument only where it is matched on, and keeps the results of the
terms that it has reduced: once `n` is a literal, `f n` is the same term, and settled, the next time. -/
def onNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

@[simp] theorem onNat_eq {α : Type} (n : Nat) (f : Nat → α) : onNat n f = f n := by cases n <;> rfl

/-- A tree over the bits of a number, the lowest first. -/
inductive Tab (β : Type) where
  | nil
  | leaf (v : β)
  | node (zero one : Tab β)
  deriving Repr, Inhabited

namespace Tab
variable {β : Type}

/-- What is at `i`, in a tree of depth `d`. -/
def get : Nat → Tab β → Nat → Option β
  | 0, .leaf v, _ => some v
  | d + 1, .node a b, i => if i % 2 = 0 then get d a (i / 2) else get d b (i / 2)
  | _, _, _ => none

/-- `v` at `i`. -/
def set : Nat → Tab β → Nat → β → Tab β
  | 0, _, _, v => .leaf v
  | d + 1, .node a b, i, v => if i % 2 = 0 then .node (set d a (i / 2) v) b else .node a (set d b (i / 2) v)
  | d + 1, _, i, v => if i % 2 = 0 then .node (set d .nil (i / 2) v) .nil else .node .nil (set d .nil (i / 2) v)

def evens : List β → List β
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

/-- The tree of depth `d` with the list's element `i` at `i`. The kernel splits the list only where it looks. -/
def ofList : Nat → List β → Tab β
  | _, [] => .nil
  | 0, a :: _ => .leaf a
  | d + 1, a :: l => .node (ofList d (evens (a :: l))) (ofList d (evens l))

theorem evens_get : ∀ (l : List β) (i : Nat), (evens l)[i]? = l[2 * i]?
  | [], i => by simp [evens]
  | [a], 0 => rfl
  | [a], i + 1 => by simp [evens, Nat.mul_add]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, i + 1 => by
    rw [evens, List.getElem?_cons_succ, evens_get l i, show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]

theorem get_nil : ∀ (d i : Nat), get d (.nil : Tab β) i = none
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem get_set : ∀ (d : Nat) (t : Tab β) (i j : Nat) (v : β),
    get d (set d t i v) j = if i % 2 ^ d = j % 2 ^ d then some v else get d t j
  | 0, _, _, _, _ => by simp [set, get, Nat.mod_one]
  | d + 1, t, i, j, v => by
    have key : (i % 2 ^ (d + 1) = j % 2 ^ (d + 1)) ↔ i % 2 = j % 2 ∧ i / 2 % 2 ^ d = j / 2 % 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, Nat.mod_mul]
      omega
    have ih := fun t => get_set d t (i / 2) (j / 2) v
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      cases t <;> simp [set, get, hi, hj, key, ih, get_nil]

theorem get_ofList : ∀ (d : Nat) (l : List β) (i : Nat), i < 2 ^ d → get d (ofList d l) i = l[i]?
  | d, [], i, _ => by cases d <;> simp [ofList, get]
  | 0, a :: l, i, h => by
    have : i = 0 := by omega
    subst this; rfl
  | d + 1, a :: l, i, h => by
    have h2 : i / 2 < 2 ^ d := by omega
    show (if i % 2 = 0 then get d (ofList d (evens (a :: l))) (i / 2) else get d (ofList d (evens l)) (i / 2)) = _
    split
    · rw [get_ofList d _ _ h2, evens_get, show 2 * (i / 2) = i by omega]
    · rw [get_ofList d _ _ h2, evens_get, show i = 2 * (i / 2) + 1 by omega, List.getElem?_cons_succ]
      congr 1; omega
end Tab

/-- A list to be read at many places. -/
structure Table (β : Type) where
  depth : Nat
  tab : Tab β

def Table.of {β : Type} (l : List β) : Table β := ⟨l.length.log2 + 1, .ofList (l.length.log2 + 1) l⟩

def Table.at {β : Type} (t : Table β) (i : Nat) : Option β := if i < 2 ^ t.depth then t.tab.get t.depth i else none

theorem Table.at_of {β : Type} (l : List β) (i : Nat) : (Table.of l).at i = l[i]? := by
  unfold Table.at Table.of
  dsimp only
  split
  · rename_i h; exact Tab.get_ofList _ _ _ h
  · rename_i h
    have := Nat.lt_log2_self (n := l.length)
    exact (List.getElem?_eq_none (by omega)).symm

/-- A number for a key, which says where a table keeps it. Different keys may have the same. -/
class Coded (κ : Type) where
  code : κ → Nat

/-- Keys with what was put for them. -/
structure Memo (κ β : Type) where
  tab : Tab (List (κ × β)) := .nil

namespace Memo
variable {κ β : Type} [DecidableEq κ] [Coded κ]

/-- The depth of the tree: 4,096 places. -/
def depth : Nat := 12

/-- What the list has for the key. -/
def look (k : κ) : List (κ × β) → Option β
  | [] => none
  | (k', v) :: l => if k' = k then some v else look k l

def find (m : Memo κ β) (k : κ) : Option β :=
  match m.tab.get depth (Coded.code k) with
  | some l => look k l
  | none => none

def insert (m : Memo κ β) (k : κ) (v : β) : Memo κ β :=
  let n := Coded.code k
  ⟨m.tab.set depth n ((k, v) :: (m.tab.get depth n).getD [])⟩

instance : GetElem? (Memo κ β) κ β fun m k => (m.find k).isSome where
  getElem m k h := (m.find k).get h
  getElem? m k := m.find k

def contains (m : Memo κ β) (k : κ) : Bool := (m.find k).isSome

@[simp] theorem getElem?_empty (k : κ) : ({} : Memo κ β)[k]? = none := by
  show Memo.find _ _ = _
  unfold find
  rw [show ({} : Memo κ β).tab = .nil from rfl, Tab.get_nil]

/-- What a table has after `insert` it had before, or it is what was put. -/
theorem getElem?_insert {m : Memo κ β} {k k' : κ} {v c : β} (h : (m.insert k v)[k']? = some c) :
    (k' = k ∧ c = v) ∨ m[k']? = some c := by
  change (m.insert k v).find k' = some c at h
  change _ ∨ m.find k' = some c
  unfold find insert at h
  dsimp only at h
  rw [Tab.get_set] at h
  generalize Coded.code k = n at h ⊢
  generalize hn' : Coded.code k' = n' at h ⊢
  by_cases e : n % 2 ^ depth = n' % 2 ^ depth
  · have same : m.tab.get depth n = m.tab.get depth n' := by
      have : ∀ (d : Nat) (t : Tab (List (κ × β))) (i j : Nat), i % 2 ^ d = j % 2 ^ d → t.get d i = t.get d j := by
        intro d
        induction d with
        | zero => intro t i j _; cases t <;> rfl
        | succ d ih =>
          intro t i j h
          rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, Nat.mod_mul] at h
          have h1 : i % 2 = j % 2 := by omega
          have h2 : i / 2 % 2 ^ d = j / 2 % 2 ^ d := by omega
          cases t with
          | node a b => simp only [Tab.get, h1, ih a _ _ h2, ih b _ _ h2]
          | _ => rfl
      exact this _ _ _ _ e
    rw [ite_eq_left e] at h
    simp only [look] at h
    split at h
    · rename_i hk
      exact .inl ⟨hk.symm, (Option.some.inj h).symm⟩
    · unfold find
      rw [hn', ← same]
      cases hg : m.tab.get depth n with
      | none => rw [hg] at h; cases h
      | some l => rw [hg] at h; exact .inr h
  · rw [ite_eq_right e] at h
    unfold find
    rw [hn']
    exact .inr h
end Memo

end Dsig.Compiler
