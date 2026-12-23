-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
Conditional binding for BankFooter.sol (retired; in Git at fe6d9a543). Model the 20-byte prefixes hashed
at *both* levels, including the parent/count commitment. Opaque siblings
may differ in their remaining bytes. Binding applies only to visible
preimages in the two compared trees. This is not global injectivity.

The host supplies a valid authenticated block and checks the byte layout,
shred identities, component boundaries and positions. The theorem starts
from these decoded nodes. No claim of SHA-256, Solidity, consensus or
serialization refinement is made here.
-/
namespace BankFooter
set_option autoImplicit false

abbrev Digest := BitVec 160
abbrev DataBytes := ByteArray

inductive Tree where
  | unknown (digest : Digest)
  | shred (bytes : DataBytes)
  | link (count : Nat) (parent : DataBytes)
  | node (left right : Tree)

inductive Input where
  | shred (bytes : DataBytes)
  | link (count : Nat) (parent : DataBytes)
  | node (left right : Digest)
  deriving BEq

def digest (h : Input → Digest) : Tree → Digest
  | .unknown d => d
  | .shred b => h (.shred b)
  | .link n b => h (.link n b)
  | .node l r => h (.node (digest h l) (digest h r))

def inputs (h : Input → Digest) : Tree → List Input
  | .unknown _ => []
  | .shred b => [.shred b]
  | .link n b => [.link n b]
  | .node l r => .node (digest h l) (digest h r) :: (inputs h l ++ inputs h r)

def Binding (h : Input → Digest) (a b : Tree) : Prop :=
  ∀ x ∈ inputs h a, ∀ y ∈ inputs h b, h x = h y → x = y

/-- The partial views agree on all jointly opened data. -/
inductive Agree : Tree → Tree → Prop where
  | left {d t} : Agree (.unknown d) t
  | right {t d} : Agree t (.unknown d)
  | shred {d} : Agree (.shred d) (.shred d)
  | link {n d} : Agree (.link n d) (.link n d)
  | node {a b c d} : Agree a c → Agree b d → Agree (.node a b) (.node c d)

theorem bind {h : Input → Digest} {a b : Tree} (bound : Binding h a b)
    (eq : digest h a = digest h b) : Agree a b := by
  induction a generalizing b with
  | unknown => exact .left
  | shred x =>
    cases b with
    | unknown => exact .right
    | _ =>
      have same := bound _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) eq
      cases same <;> exact .shred
  | link n x =>
    cases b with
    | unknown => exact .right
    | _ =>
      have same := bound _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) eq
      cases same <;> exact .link
  | node a b ihl ihr =>
    cases b with
    | unknown => exact .right
    | shred | link =>
      have same := bound _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) eq
      cases same
    | node c d =>
      have same := bound _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) eq
      obtain ⟨l,r⟩ := Input.node.inj same
      constructor
      · exact ihl (fun i hi j hj => bound i (by simp [inputs, hi]) j (by simp [inputs, hj])) l
      · exact ihr (fun i hi j hj => bound i (by simp [inputs, hi]) j (by simp [inputs, hj])) r

/-- Upper layer of n roots including the link. Duplicate the last root at
each odd width. The width, not a freely chosen path, fixes every position. -/
def reduce (n : Nat) (f : Nat → Tree) (i : Nat) : Tree :=
  .node (f (2*i)) (f (min (2*i+1) (n-1)))

def upper : Nat → Nat → (Nat → Tree) → Tree
  | 0, _, f => f 0
  | k+1, n, f => if n ≤ 1 then f 0 else upper k ((n+1)/2) (reduce n f)

def complete : Nat → Nat → Prop
  | 0, n => n = 1
  | k+1, n => n = 1 ∨ 1 < n ∧ complete k ((n+1)/2)

def last : Tree → Option (Nat × DataBytes)
  | .node _ r => last r
  | .link count parent => some (count,parent)
  | _ => none

theorem last_upper {n k : Nat} (ok : complete k n) (f : Nat → Tree) :
    last (upper k n f) = last (f (n-1)) := by
  induction k generalizing n f with
  | zero => simp [complete] at ok; simp [ok,upper]
  | succ k ih =>
    rw [complete] at ok
    rcases ok with rfl | ⟨large,smaller⟩
    · simp [upper]
    · rw [upper, ite_eq_right (by omega), ih smaller]
      simp only [reduce,last]
      have h : min (2*((n+1)/2-1)+1) (n-1) = n-1 := by omega
      rw [h]

theorem agree_last {a b : Tree} (agree : Agree a b) {x y : Nat × DataBytes}
    (la : last a = some x) (lb : last b = some y) : x = y := by
  induction agree with
  | node _ _ _ ih => exact ih la lb
  | _ => simp_all [last]

theorem project {k n : Nat} {f g : Nat → Tree} (ok : complete k n)
    (agree : Agree (upper k n f) (upper k n g)) :
    ∀ i, i < n → Agree (f i) (g i) := by
  intro i hi
  induction k generalizing n f g i with
  | zero =>
    rw [complete] at ok
    have : i = 0 := by omega
    simpa [this,upper] using agree
  | succ k ih =>
    rw [complete] at ok
    rcases ok with rfl | ⟨large,smaller⟩
    · have : i = 0 := by omega
      simpa [this,upper] using agree
    · simp only [upper, ite_eq_right (show ¬ n ≤ 1 by omega)] at agree
      have sub := ih smaller agree (i/2) (by omega)
      unfold reduce at sub
      cases sub with
      | node l r =>
        by_cases even : 2*(i/2) = i
        · rwa [even] at l
        · have odd : min (2*(i/2)+1) (n-1) = i := by omega
          rwa [odd] at r

/-- First data shred of a 32+32 FEC set is on the left at all six
levels. Each sibling in the compact witness is a 20-byte opaque prefix. -/
def first : Tree → Option DataBytes
  | .node l _ => first l
  | .shred data => some data
  | _ => none

theorem agree_first {a b : Tree} (agree : Agree a b) {x y : DataBytes}
    (la : first a = some x) (lb : first b = some y) : x = y := by
  induction agree with
  | node _ _ ih _ => exact ih la lb
  | _ => simp_all [first]

def fec : Nat → DataBytes → (Nat → Digest) → Tree
  | 0, b, _ => .shred b
  | n+1, b, p => .node (fec n b p) (.unknown (p n))

theorem first_fec (n : Nat) (b : DataBytes) (p : Nat → Digest) : first (fec n b p) = some b := by
  induction n <;> simp_all [first,fec]

/-- Projection of the opened block. The separate terminal-shred checks
in the contract limit the accepted profile further. The marker and tick
trees here are the ones computed using their first shreds. -/
structure View where
  count : Nat
  large : 3 ≤ count
  parent : DataBytes
  earlier : Nat → Digest
  marker : DataBytes
  tick : DataBytes
  markerPath : Nat → Digest
  tickPath : Nat → Digest

def row (w : View) (i : Nat) : Tree :=
  if i = w.count then .link w.count w.parent
  else if i + 1 = w.count then fec 6 w.tick w.tickPath
  else if i + 2 = w.count then fec 6 w.marker w.markerPath
  else .unknown (w.earlier i)

def tree (w : View) := upper 28 (w.count+1) (row w)

theorem last_view (w : View) (ok : complete 28 (w.count+1)) :
    last (tree w) = some (w.count,w.parent) := by
  rw [tree,last_upper ok]
  simp [row,last]

theorem first_marker (w : View) : first (row w (w.count - 2)) = some w.marker := by
  have := w.large
  rw [row, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), first_fec]

theorem first_tick (w : View) : first (row w (w.count - 1)) = some w.tick := by
  have := w.large
  rw [row, ite_eq_right (by omega), ite_eq_left (by omega), first_fec]

theorem complete_of_bound (k n : Nat) (positive : 0 < n) (fits : n ≤ 2^k) : complete k n := by
  induction k generalizing n with
  | zero => simp [complete] at *; omega
  | succ k ih =>
    rw [complete]
    rw [Nat.pow_succ] at fits
    by_cases small : n = 1
    · exact .inl small
    · exact .inr ⟨by omega,ih _ (by omega) (by omega)⟩

/-- A single accepted block binds both data shreds. The two openers
need not agree on a claimed width, parent, or any omitted sibling.
Agave's final comparison checks 32 bytes, implying the prefix equality
used here. The computational premise concerns truncated hashes. -/
theorem block_binds {h : Input → Digest} {a b : View}
    (sa : a.count ≤ 2^27) (sb : b.count ≤ 2^27)
    (bound : Binding h (tree a) (tree b))
    (same : digest h (tree a) = digest h (tree b)) :
    a.count = b.count ∧ a.parent = b.parent ∧ a.marker = b.marker ∧ a.tick = b.tick := by
  have ca := complete_of_bound 28 (a.count+1) (by omega) (by omega)
  have cb := complete_of_bound 28 (b.count+1) (by omega) (by omega)
  have eq := bind bound same
  have sides := agree_last eq (last_view a ca) (last_view b cb)
  have count := congrArg Prod.fst sides
  change a.count = b.count at count
  refine ⟨count,congrArg Prod.snd sides,?_⟩
  unfold tree at eq
  rw [← count] at eq
  have entries := project ca eq
  constructor
  · have fb := first_marker b
    rw [← count] at fb
    exact agree_first (entries (a.count - 2) (by omega)) (first_marker a) fb
  · have fb := first_tick b
    rw [← count] at fb
    exact agree_first (entries (a.count - 1) (by omega)) (first_tick a) fb

#print axioms block_binds
end BankFooter
