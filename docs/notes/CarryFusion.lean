import Std

/-!
Joint trace factorization for DreggFiVault's _insertLeaf, changed-count
_commitRoot, and dreggference-wire's check_publication. The store starts at
the first frontier slot. Each trace entry keeps all four ordered words AND
their hash, so reuse is witnessed before any encoding or collision assumption.
Run from panzk/lean with `lean -j2 ../../docs/notes/CarryFusion.lean`.
-/
namespace CarryFusion

abbrev Quad (α : Type) := α × α × α × α
abbrev Hash (α : Type) := Quad α → α
abbrev Store (α : Type) := Nat → α
abbrev Trace (α : Type) := List (Quad α × α)

structure Run (α : Type) where
  root : α
  steps : Trace α

structure Write (α : Type) where
  slot : Nat
  value : α
  steps : Trace α

variable {α : Type}

def up (s : Store α) : Store α := fun k => s (k + 3)
def put (s : Store α) (j : Nat) (v : α) : Store α := fun k => if k = j then v else s k

theorem up_here (s : Store α) (j : Nat) (v : α) (h : j < 3) :
    up (put s j v) = up s := by
  funext k
  simp [up, put, show k + 3 ≠ j by omega]

theorem up_there (s : Store α) (j : Nat) (v : α) :
    up (put s (j + 3) v) = put (up s) j v := by
  funext k
  simp [up, put]

def empty (z : α) : Quad α := (z,z,z,z)

/-- Four lanes of the vault's fold, low to high. -/
def lanes (s : Store α) (z x : α) : Nat → Quad α
  | 0 => (x,z,z,z)
  | 1 => (s 0,x,z,z)
  | 2 => (s 0,s 1,x,z)
  | _ => (s 0,s 1,s 2,x)

/-- The one extra occupied position after a non-carrying increment
reads the write. Later positions in the row remain padding. -/
theorem forward (s : Store α) (z x : α) (j : Nat) (h : j < 3) :
    lanes (put s j x) z z (j+1) = lanes s z x j := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [lanes, put]

/-- Number of trailing 3s, bounded by the tree depth. -/
def carries : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, i => if i % 4 = 3 then carries d (i/4) + 1 else 0

def target (d i : Nat) :=
  let t := carries d i
  3*t + i / 4^t % 4

variable (H : Hash α)

/-- The successful insertion loop. At depth zero the remaining index
is zero for a valid insertion, so slot zero here is the overflow slot. -/
def insert : Nat → Nat → Store α → α → Write α
  | 0, _, _, x => ⟨0,x,[]⟩
  | d+1, i, s, x =>
    if i % 4 = 3 then
      let q : Quad α := (s 0,s 1,s 2,x)
      let w := insert d (i/4) (up s) (H q)
      ⟨w.slot + 3, w.value, (q,H q) :: w.steps⟩
    else ⟨i % 4,x,[]⟩

/-- The same fold starts at (count, poststate, z, z) for publication and
(index, prestate, z, cm) for the fused path. After d shifts a nonzero
residual count selects the full-tree slot. The loop trace is still kept. -/
def walk : Nat → Nat → Store α → α → α → Run α
  | 0, i, s, _, x => ⟨if i = 0 then x else s 0, []⟩
  | d+1, i, s, z, x =>
    let q := lanes s z x (i % 4)
    let r := walk d (i/4) (up s) (H (empty z)) (H q)
    ⟨r.root, (q,H q) :: r.steps⟩

def zeros : Nat → α → Trace α
  | 0, _ => []
  | d+1, z => (empty z,H (empty z)) :: zeros d (H (empty z))

def publish (d i : Nat) (s : Store α) (z x : α) : Run α :=
  let w := insert H d i s x
  walk H d (i+1) (put s w.slot w.value) z z

/-- This is a stream of whole sibling words in row-major order. -/
def tape : Nat → Nat → Store α → List α
  | 0, _, _ => []
  | d+1, i, s => [s 0,s 1,s 2].take (i % 4) ++ tape d (i/4) (up s)

/-- An independent consuming parser. Short input fails here. Long input
fails at depth zero, matching verify_receipts' exact-length condition. -/
def readRow (z x : α) : Nat → List α → Option (Quad α × List α)
  | 0, xs => some ((x,z,z,z),xs)
  | 1, a :: xs => some ((a,x,z,z),xs)
  | 2, a :: b :: xs => some ((a,b,x,z),xs)
  | 3, a :: b :: c :: xs => some ((a,b,c,x),xs)
  | _, _ => none

def check : Nat → Nat → List α → α → α → Option (Run α)
  | 0, _, xs, _, x => if xs.isEmpty then some ⟨x,[]⟩ else none
  | d+1, i, xs, z, x => do
    let (q,rest) ← readRow z x (i % 4) xs
    let r ← check d (i/4) rest (H (empty z)) (H q)
    return ⟨r.root, (q,H q) :: r.steps⟩

theorem fits {d i : Nat} (h : i < 4^(d+1)) : i / 4 < 4^d := by
  rw [Nat.pow_succ] at h
  omega

theorem parse_row (s : Store α) (z x : α) (i : Nat) (xs : List α) :
    readRow z x (i%4) ([s 0,s 1,s 2].take (i%4) ++ xs) =
      some (lanes s z x (i%4),xs) := by
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> rfl

theorem consumer (d i : Nat) (s : Store α) (z x : α) (h : i < 4^d) :
    check H d i (tape d i s) z x = some (walk H d i s z x) := by
  induction d generalizing i s z x with
  | zero =>
    have : i = 0 := by simpa using h
    subst i
    rfl
  | succ d ih =>
    simp [check, tape, parse_row, ih _ _ _ _ (fits h), walk]

@[simp] theorem walk_length (d i : Nat) (s : Store α) (z x : α) :
    (walk H d i s z x).steps.length = d := by
  induction d generalizing i s z x <;> simp [walk, *]

@[simp] theorem zeros_length (d : Nat) (z : α) : (zeros H d z).length = d := by
  induction d generalizing z <;> simp [zeros, *]

theorem isFull (d i : Nat) (h : i < 4^d) :
    carries d i = d ↔ i+1 = 4^d := by
  induction d generalizing i with
  | zero => simp [carries] at h ⊢; omega
  | succ d ih =>
    have hrec := ih _ (fits h)
    rw [Nat.pow_succ]
    by_cases e : i%4 = 3 <;> simp [carries, e] <;> omega

theorem target_up (d i : Nat) (h : i%4 = 3) :
    target (d+1) i = target d (i/4) + 3 := by
  simp only [target, carries, ite_eq_left h, Nat.pow_succ', Nat.div_div_eq_div_mul]
  omega

/-- Recover the write from the path at position t, including t = 0.
Resolve all the publication inputs: first t empty nodes, then precisely
the remaining steps of the same path. No premise about unused slots. -/
theorem vault (d i : Nat) (s : Store α) (z x : α) (h : i < 4^d) :
    let t := carries d i
    let w := insert H d i s x
    let p := walk H d i s z x
    let c := publish H d i s z x
    w.slot = target d i ∧
    w.steps = p.steps.take t ∧
    (x :: p.steps.map Prod.snd)[t]? = some w.value ∧
    c.steps = (zeros H d z).take t ++ p.steps.drop t ∧
    c.root = p.root := by
  induction d generalizing i s z x with
  | zero =>
    have : i = 0 := by simpa using h
    subst i
    simp [target, carries, publish, insert, walk, put]
  | succ d ih =>
    by_cases e : i % 4 = 3
    · have hi := ih (i/4) (up s) (H (empty z)) (H (s 0,s 1,s 2,x)) (fits h)
      have hlow : (i+1)%4 = 0 := by omega
      have hhigh : (i+1)/4 = i/4 + 1 := by omega
      simp only [publish] at hi
      simp only [publish, insert, target_up d i e, carries, e, ite_true, walk, hlow, hhigh,
        lanes, up_there, List.take_succ_cons, List.map_cons, List.getElem?_cons_succ,
        List.drop_succ_cons, zeros, List.cons_append]
      obtain ⟨a,b,c,f,g⟩ := hi
      exact ⟨congrArg (· + 3) a, congrArg (_ :: ·) b, c, congrArg (_ :: ·) f, g⟩
    · have small : i%4 < 3 := by omega
      have hlow : (i+1)%4 = i%4 + 1 := by omega
      have hhigh : (i+1)/4 = i/4 := by omega
      simp [target, carries, publish, insert, e, walk, hlow, hhigh,
        forward s z x _ small, up_here s _ x small]

/-- One evaluation of H per table entry. Only the next zero is needed
from each entry. The full entry also records the public preimage. -/
def shared (i : Nat) (s : Store α) (z x : α) : Trace α → Run α
  | [] => ⟨x,[]⟩
  | (_,next) :: zs =>
    let q := lanes s z x (i%4)
    let y := H q
    let r := shared (i/4) (up s) next y zs
    ⟨r.root, (q,y) :: r.steps⟩

theorem shared_eq (d i : Nat) (s : Store α) (z x : α) (h : i < 4^d) :
    shared H i s z x (zeros H d z) = walk H d i s z x := by
  induction d generalizing i s z x with
  | zero =>
    have : i = 0 := by simpa using h
    simp [shared, walk, zeros, this]
  | succ d ih =>
    simp [shared, zeros, walk, ih _ _ _ _ (fits h)]

/-- Reconstruct the two vault traces and the consumer trace by projecting
a single path. The public table is supplied independently of the witness. -/
def fused (i : Nat) (s : Store α) (z x : α) (zs : Trace α) :
    Option (Write α × Run α × Run α) := do
  let p := shared H i s z x zs
  let t := carries zs.length i
  let v ← (x :: p.steps.map Prod.snd)[t]?
  let w : Write α := ⟨target zs.length i, v, p.steps.take t⟩
  let c : Run α := ⟨p.root, zs.take t ++ p.steps.drop t⟩
  return (w,c,p)

theorem joint (d i : Nat) (s : Store α) (z x : α) (xs : List α)
    (h : i < 4^d) (binding : xs = tape d i s) :
    let zs := zeros H d z
    let p := shared H i s z x zs
    p.steps.length = d ∧
    check H d i xs z x = some p ∧
    fused H i s z x zs = some (insert H d i s x, publish H d i s z x, p) := by
  subst xs
  obtain ⟨a,b,c,f,g⟩ := vault H d i s z x h
  simp [shared_eq H d i s z x h, consumer H d i s z x h, fused, c, ← a, ← b, ← f, ← g]

theorem carries_le (d i : Nat) : carries d i ≤ d := by
  induction d generalizing i with
  | zero => simp [carries]
  | succ d ih =>
    rw [carries]
    split
    · exact Nat.succ_le_succ (ih _)
    · omega

/-- Literal quad counts include a separate zero chain in each of the
publication and consumer loops, even when the full-tree load wins. -/
theorem counts (d i : Nat) (s : Store α) (z x : α) (h : i < 4^d) :
    let zs := zeros H d z
    let p := shared H i s z x zs
    let evm := (insert H d i s x).steps.length +
      (publish H d i s z x).steps.length + zs.length
    evm = 2*d + carries d i ∧
    evm + p.steps.length + zs.length = 4*d + carries d i ∧
    p.steps.length = d := by
  obtain ⟨_,b,_⟩ := vault H d i s z x h
  simp [b, shared_eq H d i s z x h, publish, Nat.min_eq_left (carries_le d i)]
  <;> omega

theorem full_root (d : Nat) (s : Store α) (z x : α) :
    (walk H d (4^d) s z x).root = s (3*d) := by
  induction d generalizing s z x with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ 3 d]
    simp [walk, Nat.pow_succ, ih, up]

/-- At capacity the whole publication loop is public, the write supplies
the root directly, and the entire variable path belongs to insertion. -/
theorem full (d i : Nat) (s : Store α) (z x : α) (last : i+1 = 4^d) :
    let w := insert H d i s x
    let p := walk H d i s z x
    let c := publish H d i s z x
    w.slot = 3*d ∧ w.value = p.root ∧ w.steps = p.steps ∧
    c.steps = zeros H d z ∧ c.root = p.root := by
  have h : i < 4^d := by omega
  have t := (isFull d i h).mpr last
  obtain ⟨a,b,_,f,g⟩ := vault H d i s z x h
  simp [target, t, Nat.div_eq_of_lt h] at a
  have val : (insert H d i s x).value = (walk H d i s z x).root := by
    simpa [publish, last, full_root, a, put] using g
  simp [a, val, b, f, g, t, List.take_of_length_le, List.drop_eq_nil_of_le]

example : carries 16 255 = 4 ∧ 30 + target 16 255 = 42 := by decide
example : carries 16 (4^16 - 1) = 16 ∧ 30 + target 16 (4^16 - 1) = 78 := by decide

/-! ## Exact load addresses, including the full-tree override -/

/-- Occupied slots in the fold, with the final overflow load if needed. -/
def slots : Nat → Nat → Nat → List Nat
  | 0, i, b => if i = 0 then [] else [b]
  | d+1, i, b => [b,b+1,b+2].take (i%4) ++ slots d (i/4) (b+3)

/-- Loads during the carry loop. -/
def carrySlots : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | d+1, i, b =>
    if i%4 = 3 then [b,b+1,b+2] ++ carrySlots d (i/4) (b+3) else []

theorem tape_slots (d i b : Nat) (mem : Store α) (h : i < 4^d) :
    tape d i (fun j => mem (b+j)) = (slots d i b).map mem := by
  induction d generalizing i b with
  | zero =>
    have : i = 0 := by simpa using h
    simp [tape, slots, this]
  | succ d ih =>
    have eq : up (fun j => mem (b+j)) = fun j => mem (b+3+j) := by
      funext j
      simp [up, Nat.add_assoc, Nat.add_comm j 3]
    simp [tape, slots, eq, ih _ _ (fits h), List.map_take]

theorem slots_ge (d i b : Nat) : ∀ j ∈ slots d i b, b ≤ j := by
  induction d generalizing i b with
  | zero =>
    simp only [slots]
    split <;> simp
  | succ d ih =>
    intro j hj
    rw [slots, List.mem_append] at hj
    rcases hj with hh | ht
    · have hm := List.mem_of_mem_take hh
      simp at hm
      omega
    · have := ih _ _ _ ht
      omega

/-- The verifier's prestate reads split into the insertion reads and a
suffix. Publication inserts the new write between the old target-row
words and higher rows, preserving the order of all other reads.
Even at capacity it reads the write once, through the overflow branch. -/
theorem accesses (d i b : Nat) (h : i < 4^d) :
    let first := carrySlots d i b
    let j := b + target d i
    first.length = 3*carries d i ∧
    j ∉ slots d i b ∧
    ∃ row rest, slots d i b = first ++ row ++ rest ∧
      slots d (i+1) b = row ++ j :: rest := by
  induction d generalizing i b with
  | zero =>
    have : i = 0 := by simpa using h
    refine ⟨by rfl, ?_, [], [], ?_, ?_⟩ <;> simp [carrySlots, slots, target, carries, this]
  | succ d ih =>
    by_cases e : i%4 = 3
    · obtain ⟨len,fresh,row,rest,a,c⟩ := ih _ (b+3) (fits h)
      have hlow : (i+1)%4 = 0 := by omega
      have hhigh : (i+1)/4 = i/4 + 1 := by omega
      have shift : b + target (d+1) i = b+3 + target d (i/4) := by
        rw [target_up d i e]
        omega
      refine ⟨?_, ?_, row, rest, ?_, ?_⟩
      · simp [carrySlots, e, carries, len]; omega
      · simp [shift, slots, e, fresh]; omega
      · simp [slots, e, carrySlots, a]
      · simp [slots, hlow, hhigh, c, shift]
    · have hlow : (i+1)%4 = i%4 + 1 := by omega
      have hhigh : (i+1)/4 = i/4 := by omega
      have digit : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 := by omega
      have fresh : b+i%4 ∉ slots d (i/4) (b+3) := by
        intro hm
        have := slots_ge _ _ _ _ hm
        omega
      refine ⟨by simp [carrySlots, carries, e], ?_, [b,b+1,b+2].take (i%4), slots d (i/4) (b+3),
        by simp [carrySlots, e, slots], ?_⟩
      · rcases digit with ha | ha | ha <;> simp [slots, target, carries, ha] at fresh ⊢ <;> omega
      · rcases digit with ha | ha | ha <;> simp [slots, hlow, hhigh, target, carries, ha]

/-- The two vault loops together load one more frontier word than the
length of the verifier's witness, independently of the carry length. -/
theorem read_count (d i b : Nat) (mem : Store α) (h : i < 4^d) :
    (carrySlots d i b).length + (slots d (i+1) b).length =
      (tape d i (fun k => mem (b+k))).length + 1 := by
  obtain ⟨_,_,row,rest,a,c⟩ := accesses d i b h
  rw [tape_slots d i b mem h, List.length_map, a, c]
  simp
  <;> omega

example : slots 16 255 30 = List.range' 30 12 ∧ slots 16 256 30 = [42] := by decide
example : slots 16 5 30 = [30,33] ∧ slots 16 6 30 = [30,31,33] := by decide
example : slots 16 (4^16) 30 = [78] := by decide

end CarryFusion
