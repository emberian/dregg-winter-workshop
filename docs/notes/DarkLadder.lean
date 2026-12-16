/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/DarkLadder.lean

Ideal, fee-free, reversible one-lot marginal prices. Input is a validated
merge in stable order. Its first k edges hold quote, the rest hold base.
No cryptography, machine widths, order scheduling or ledger realization.
-/
namespace DarkLadder

structure Lot where
  owner : Nat
  price : Nat
  deriving DecidableEq, Repr

abbrev Ordered (xs : List Lot) := xs.Pairwise (fun a b => a.price ≤ b.price)

def cost : List Lot → Nat
  | [] => 0
  | a :: xs => a.price + cost xs

-- The sum of positive parts at one supporting price. This is additive
-- across LPs, including when several owners share the boundary price.
def discount (p : Nat) : List Lot → Nat
  | [] => 0
  | a :: xs => (p - a.price) + discount p xs

theorem additive (p : Nat) (a b : List Lot) :
    discount p (a ++ b) = discount p a + discount p b := by
  induction a with
  | nil => simp [discount]
  | cons x a ih => simp [discount, ih, Nat.add_assoc]

-- Lower certificate for any selection, even one ignoring per-owner prefixes.
theorem lower {xs ys : List Lot} (sub : ys.Sublist xs) (p : Nat) :
    p * ys.length ≤ cost ys + discount p xs := by
  induction sub with
  | slnil => simp
  | cons a _ ih => simp only [discount]; omega
  | cons_cons a _ ih =>
    simp only [List.length_cons, Nat.mul_succ, cost, discount]
    omega

private theorem exhausted (xs : List Lot) {a : Lot} (h : a ∈ xs) :
    a.price ≤ cost xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [cost]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

def Boundary (a b : List Lot) (p : Nat) : Prop :=
  (∀ x ∈ a, x.price ≤ p) ∧ (∀ y ∈ b, p ≤ y.price)

theorem boundary_exists {a b : List Lot} (h : Ordered (a ++ b)) :
    ∃ p, Boundary a b p := by
  cases b with
  | nil => exact ⟨cost a, fun _ hx => exhausted _ hx, by simp⟩
  | cons v vs =>
    obtain ⟨_, hr, cross⟩ := List.pairwise_append.mp h
    refine ⟨v.price, fun x hx => cross x hx v (by simp), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hr).1 y hy

theorem tight {a b : List Lot} {p : Nat} (h : Boundary a b p) :
    p * a.length = cost a + discount p (a ++ b) := by
  obtain ⟨ha,hb⟩ := h
  have zero : discount p b = 0 := by
    induction b with
    | nil => rfl
    | cons x xs ih =>
      have hx := hb x (by simp)
      have ht := ih fun y hy => hb y (List.mem_cons_of_mem _ hy)
      simp [discount, Nat.sub_eq_zero_of_le hx, ht]
  rw [additive, zero, Nat.add_zero]
  induction a with
  | nil => simp [cost, discount]
  | cons x xs ih =>
    have hx := ha x (by simp)
    have ht := ih fun y hy => ha y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, Nat.mul_succ, cost, discount]
    omega

-- The dual certificate can be checked without replaying a search.
theorem prefix_optimal {xs : List Lot} (h : Ordered xs) (k : Nat) (hk : k ≤ xs.length) :
    (∃ p, p*k = cost (xs.take k) + discount p xs) ∧
    (∀ ys : List Lot, ys.Sublist xs → ys.length = k → cost (xs.take k) ≤ cost ys) := by
  obtain ⟨p, hp⟩ := boundary_exists (a := xs.take k) (b := xs.drop k)
    (by rw [List.take_append_drop]; exact h)
  have t := tight hp
  rw [List.take_append_drop, List.length_take_of_le hk] at t
  refine ⟨⟨p, t⟩, ?_⟩
  intro ys sub len
  have lb := lower sub p
  rw [len] at lb
  omega

def owned (i : Nat) (xs : List Lot) := xs.filter (fun x => x.owner == i)
def remove (i : Nat) (xs : List Lot) := xs.filter (fun x => x.owner != i)

-- The only owner payout in this model. No history or cumulative volume input.
def payout (i : Nat) (xs : List Lot) (k : Nat) : Nat × Nat :=
  ((owned i (xs.drop k)).length, cost (owned i (xs.take k)))

private theorem others (xs : List Lot) {i j : Nat} (hne : j ≠ i) :
    owned j (remove i xs) = owned j xs := by
  unfold owned remove
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : x.owner = j
  · simp [h, hne]
  · simp [h]

theorem keep_order {xs : List Lot} (h : Ordered xs) (i : Nat) :
    Ordered (remove i xs) := List.Pairwise.filter _ h

-- The global optimum selects a prefix of every individual policy.
theorem owner_prefix (xs : List Lot) (k i : Nat) :
    (owned i xs).take (owned i (xs.take k)).length = owned i (xs.take k) := by
  have eq : owned i xs = owned i (xs.take k) ++ owned i (xs.drop k) := by
    unfold owned
    rw [← List.filter_append, List.take_append_drop]
  rw [eq, List.take_left]

private theorem partition (xs : List Lot) (i : Nat) :
    (owned i xs).length + (remove i xs).length = xs.length ∧
    cost (owned i xs) + cost (remove i xs) = cost xs := by
  unfold owned remove
  induction xs with
  | nil => simp [cost]
  | cons a xs ih =>
    by_cases h : a.owner = i <;> simp [h, cost] <;> omega

-- After paying exactly the departing owner's X and Y, all remaining
-- claims are backed by the remaining lots on the correct side.
theorem tap_conserves (xs : List Lot) (k i : Nat) :
    let rest := remove i xs
    let next := (remove i (xs.take k)).length
    (payout i xs k).1 + (rest.drop next).length = (xs.drop k).length ∧
    (payout i xs k).2 + cost (rest.take next) = cost (xs.take k) := by
  have split : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  dsimp only [payout]
  rw [split, List.drop_left, List.take_left]
  exact ⟨(partition (xs.drop k) i).1, (partition (xs.take k) i).2⟩

-- Delete the exiting owner's edges on BOTH sides of the cursor.
theorem tap_out (xs : List Lot) (k : Nat) {i j : Nat} (hne : j ≠ i) :
    payout j (remove i xs) (remove i (xs.take k)).length = payout j xs k := by
  have split : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  unfold payout
  rw [split, List.drop_left, List.take_left, others _ hne, others _ hne]

-- Positive payment moves quote to the vault. Negative payment releases it.
def payment (xs : List Lot) (a b : Nat) : Int :=
  (cost (xs.take b) : Int) - (cost (xs.take a) : Int)

theorem telescope (xs : List Lot) (a b c : Nat) :
    payment xs a b + payment xs b c = payment xs a c := by
  unfold payment
  omega

-- Both paths finish with the same owner balances at k=3.
private def demo : List Lot :=
  [⟨1,1⟩,⟨0,2⟩,⟨1,3⟩,⟨0,4⟩,⟨0,6⟩,⟨1,7⟩,⟨1,8⟩,⟨0,9⟩]

example : payment demo 2 5 = 13 ∧ payment demo 5 3 = -10 ∧
    payment demo 2 3 = 3 ∧ payout 0 demo 3 = (3,2) ∧ payout 1 demo 3 = (2,4) := by
  decide

-- Separate queue calculation for sequential requests which allow partial
-- fills. A fixed book has cursor bounds [0, capacity]. Never clip a debt.
structure Block where
  shift : Int
  lo : Int
  hi : Int
  valid : lo ≤ hi

def applyBlock (b : Block) (x : Int) : Int := max b.lo (min b.hi (x + b.shift))

theorem monotone (b : Block) {x y : Int} (h : x ≤ y) :
    applyBlock b x ≤ applyBlock b y := by
  unfold applyBlock
  omega

def follow (a b : Block) : Block :=
  ⟨a.shift + b.shift, applyBlock b a.lo, applyBlock b a.hi, monotone b a.valid⟩

theorem compose (a b : Block) (x : Int) :
    applyBlock (follow a b) x = applyBlock b (applyBlock a x) := by
  have ha := a.valid
  have hb := b.valid
  simp only [applyBlock, follow]
  omega

theorem associative (a b c : Block) :
    follow (follow a b) c = follow a (follow b c) := by
  simp only [follow, Int.add_assoc]
  congr 1
  · exact (compose b c a.lo).symm
  · exact (compose b c a.hi).symm

-- Ledger balances are tracked separately from what the ladder owes.
structure Vault where
  book : List Lot
  k : Nat
  x : Int
  y : Int

def Backed (v : Vault) : Prop :=
  Ordered v.book ∧ v.k ≤ v.book.length ∧
  v.x = ((v.book.drop v.k).length : Int) ∧ v.y = (cost (v.book.take v.k) : Int)

def move (v : Vault) (k : Nat) : Vault :=
  ⟨v.book, k, v.x - ((k : Int) - v.k), v.y + payment v.book v.k k⟩

def leave (v : Vault) (i : Nat) : Vault :=
  let pay := payout i v.book v.k
  ⟨remove i v.book, (remove i (v.book.take v.k)).length, v.x - pay.1, v.y - pay.2⟩

inductive Step (v : Vault) : Vault → Prop
  | trade (k : Nat) (ok : k ≤ v.book.length) : Step v (move v k)
  | exit (i : Nat) (active : owned i v.book ≠ []) : Step v (leave v i)

theorem funded_step {v w : Vault} (h : Backed v) (s : Step v w) : Backed w := by
  obtain ⟨ord, bound, hx, hy⟩ := h
  cases s with
  | trade k ok =>
    refine ⟨ord, ok, ?_, ?_⟩
    · simp only [move, List.length_drop] at hx ⊢
      omega
    · simp only [move, payment]
      omega
  | exit i _ =>
    have hp := tap_conserves v.book v.k i
    have sub := (List.take_sublist v.k v.book).filter (fun x => x.owner != i)
    refine ⟨keep_order ord i, sub.length_le, ?_, ?_⟩ <;>
      dsimp only [leave] at hp ⊢ <;> omega

inductive Run (v : Vault) : Vault → Prop
  | start : Run v v
  | next {w u : Vault} (r : Run v w) (s : Step w u) : Run v u

theorem funded_run {v w : Vault} (h : Backed v) (r : Run v w) : Backed w := by
  induction r with
  | start => exact h
  | next _ s ih => exact funded_step ih s

theorem cannot_exit_again (v : Vault) (i : Nat) :
    owned i (leave v i).book = [] := by
  simp only [leave, owned, remove, List.filter_filter]
  apply List.filter_eq_nil_iff.mpr
  intro a _
  simp

private theorem del_comm (xs : List Lot) (i j : Nat) :
    remove i (remove j xs) = remove j (remove i xs) := by
  simp only [remove, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

private theorem del_prefix (xs : List Lot) (i k : Nat) :
    (remove i xs).take (remove i (xs.take k)).length = remove i (xs.take k) := by
  have eq : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  rw [eq, List.take_left]

theorem adjacent_exits (v : Vault) {i j : Nat} (h : i ≠ j) :
    leave (leave v i) j = leave (leave v j) i := by
  simp only [leave, del_prefix, tap_out v.book v.k h, tap_out v.book v.k (Ne.symm h)]
  rw [del_comm v.book j i, del_comm (v.book.take v.k) j i]
  congr 1 <;> omega

-- Ledger order matters. At k=2, the next edge belongs to B and costs 3.
-- If B leaves first, the next remaining edge belongs to A and costs 4.
example : payment demo 2 3 = 3 ∧ payment (remove 1 demo) 1 2 = 4 := by decide

end DarkLadder
