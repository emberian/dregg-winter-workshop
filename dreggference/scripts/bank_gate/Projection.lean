-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Difference
import ImageBook
import BankMix

/-!
Connect BankGate's decoded row checks to the signed-difference reduction.
The cryptographic premises are separate. The image cache must open its
(key, vector digest) to the same full account image. The accepted bank
hash must actually bind both endpoints. Neither follows from this file.
-/
namespace Projection
open SignedDifference
set_option autoImplicit false

structure Row where
  key : Nat
  old : Option Image
  new : Option Image

def Valid (key : Image → Nat) (r : Row) :=
  r.old ≠ r.new ∧ ∀ x, r.old = some x ∨ r.new = some x → key x = r.key

def delta (rs : List Row) : Delta :=
  ⟨rs.filterMap Row.new,rs.filterMap Row.old⟩

/-- The strictly increasing key and positive-image checks do real work.
A repeated or unchanged row can otherwise insert cancelling terms. -/
theorem canonical (key : Image → Nat) (rs : List Row)
    (order : rs.Pairwise (fun x y => x.key < y.key))
    (valid : ∀ r ∈ rs, Valid key r) : Canonical (delta rs) rs.length := by
  induction rs with
  | nil => constructor <;> simp [delta]
  | cons r rs ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp order
    have tail : ∀ x ∈ rs, Valid key x := fun x hx => valid x (by simp [hx])
    obtain ⟨post,pre,disj,_,_⟩ := ih ord tail
    obtain ⟨ne,eq⟩ := valid r (by simp)
    have after (x : Image) (h : x ∈ (delta rs).post ∨ x ∈ (delta rs).pre) :
        r.key < key x := by
      simp only [delta,List.mem_filterMap] at h
      rcases h with ⟨t,m,e⟩ | ⟨t,m,e⟩
      · rw [(tail t m).2 x (.inr e)]
        exact lt _ m
      · rw [(tail t m).2 x (.inl e)]
        exact lt _ m
    have outside (x : Image) (h : r.old = some x ∨ r.new = some x) :
        x ∉ (delta rs).post ∧ x ∉ (delta rs).pre := by
      constructor
      · intro hx
        have step := after x (.inl hx)
        rw [eq _ h] at step
        omega
      · intro hx
        have step := after x (.inr hx)
        rw [eq _ h] at step
        omega
    refine ⟨?_,?_,?_,List.length_filterMap_le _ _, List.length_filterMap_le _ _⟩
    · cases h : r.new with
      | none => simpa [delta,h] using post
      | some x => simpa [delta,h] using And.intro (outside x (.inr h)).1 post
    · cases h : r.old with
      | none => simpa [delta,h] using pre
      | some x => simpa [delta,h] using And.intro (outside x (.inl h)).2 pre
    · intro x hx hy
      simp only [delta,List.mem_filterMap,List.mem_cons] at hx hy
      obtain ⟨n,hn,nn⟩ := hx
      obtain ⟨o,ho,oo⟩ := hy
      rcases hn with rfl | hn <;> rcases ho with rfl | ho
      · exact ne (oo.trans nn.symm)
      · exact (outside x (.inr nn)).2 (List.mem_filterMap.mpr ⟨_,ho,oo⟩)
      · exact (outside x (.inl oo)).1 (List.mem_filterMap.mpr ⟨_,hn,nn⟩)
      · exact disj x (List.mem_filterMap.mpr ⟨_,hn,nn⟩) (List.mem_filterMap.mpr ⟨_,ho,oo⟩)

theorem publication_or_relation (key : Image → Nat) (rs : List Row)
    (order : rs.Pairwise (fun x y => x.key < y.key))
    (valid : ∀ r ∈ rs, Valid key r)
    (real : Delta) (n : Nat) (auth : Canonical real n)
    (parent : Coord → Int) (L : Lattice)
    (same : advance parent (delta rs) L = advance parent real L)
    (row : Row) (used : row ∈ rs) (img : Image) (opened : row.new = some img) :
    img ∈ real.post ∨ Relation L (2*rs.length + 2*n) img := by
  by_cases ok : img ∈ real.post
  · exact .inl ok
  · exact .inr (false_positive (canonical key rs order valid) auth parent L same img
      (List.mem_filterMap.mpr ⟨_,used,opened⟩) ok)

#print axioms canonical
#print axioms publication_or_relation
end Projection

/-! Binding at the compared preimages suffices for the short ProgramData
path. The root step is distinct from the lower chaining steps. Every
path has the same fixed depth for the enrolled code length. -/
namespace CodePath
set_option autoImplicit false
variable {CV Head Digest : Type}

def fold (parent : CV → CV → CV) (v : CV) (reverseSiblings : List CV) : CV :=
  match reverseSiblings with
  | [] => v
  | r :: rs => parent (fold parent v rs) r

def Binds (parent : CV → CV → CV) (v w : CV) : List CV → List CV → Prop
  | [], [] => True
  | r :: rs, t :: ts =>
    (parent (fold parent v rs) r = parent (fold parent w ts) t →
      fold parent v rs = fold parent w ts ∧ r = t) ∧ Binds parent v w rs ts
  | _,_ => False

theorem unique {parent : CV → CV → CV} {v w : CV} {rs ts : List CV}
    (h : Binds parent v w rs ts) (same : fold parent v rs = fold parent w ts) :
    v = w ∧ rs = ts := by
  induction rs generalizing ts with
  | nil => cases ts <;> simp_all [Binds,fold]
  | cons r rs ih =>
    cases ts with
    | nil => simp [Binds] at h
    | cons t ts =>
      simp only [Binds] at h
      obtain ⟨prior,eq⟩ := h.1 same
      obtain ⟨head,tail⟩ := ih h.2 prior
      exact ⟨head,by rw [eq,tail]⟩

theorem replace_balance (leaf : Nat → Head → CV) (parent : CV → CV → CV)
    (root : CV → CV → Digest) (a b : Head) (xs ys : List CV) (x y : CV)
    (headBinding : leaf 0 a = leaf 0 b → a = b)
    (inside : Binds parent (leaf 0 a) (leaf 0 b) xs ys)
    (rootBinding : root (fold parent (leaf 0 a) xs) x = root (fold parent (leaf 0 b) ys) y →
        fold parent (leaf 0 a) xs = fold parent (leaf 0 b) ys ∧ x = y)
    (enrolled : root (fold parent (leaf 0 a) xs) x = root (fold parent (leaf 0 b) ys) y) :
    ∀ (n : Nat) (expand : CV → CV → List UInt8),
      expand (fold parent (leaf n a) xs) x = expand (fold parent (leaf n b) ys) y := by
  obtain ⟨eq,last⟩ := rootBinding enrolled
  obtain ⟨same,path⟩ := unique inside eq
  intro n expand
  rw [headBinding same,path,last]

#print axioms replace_balance
end CodePath
