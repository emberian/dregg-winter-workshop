import Std

/-!
# What decisions can fit inside a fixed payment shape?

A worker may assign each indivisible output to one of n+1 recipients,
including themselves. A split is a vector of requested totals. Output
amounts are fixed before the decision. We prove exactly when *all* splits
can be realized and compile both the denominations and their routing.

This model assumes one independently usable destination per output and
unrestricted assignment. Hiding a destination, authenticating the decision,
paying fees, and recovering several notes require separate mechanisms.
-/
namespace Coordination.Denominations

/-- In order, assign the head coin to recipient a.length. Demand is natural
valued. No recipient may be overpaid, and no coin is divided or omitted. -/
inductive Route : List Nat → List Nat → List Nat → Prop where
  | done (r : List Nat) (h : r.sum = 0) : Route [] r []
  | give (d : Nat) (a : List Nat) (x : Nat) (b : List Nat)
      {ds i : List Nat} (rest : Route ds (a ++ x :: b) i) :
      Route (d :: ds) (a ++ (d+x) :: b) (a.length :: i)

theorem Route.conservation {ds r i : List Nat} (h : Route ds r i) :
    ds.sum = r.sum ∧ i.length = ds.length := by
  induction h with
  | done _ zero => simp [zero]
  | give _ _ _ _ _ ih =>
    simp only [List.sum_append, List.sum_cons, List.length_cons] at *
    omega

/-- Move the first request with enough room down by d. -/
def place (d : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs =>
    if d ≤ x then some (0, (x-d)::xs)
    else (place d xs).map fun (j,ys) => (j+1, x::ys)

def route : List Nat → List Nat → Option (List Nat)
  | [], r => if r.sum = 0 then some [] else none
  | d::ds, r => do
    let (j, r') ← place d r
    return j :: (← route ds r')

private theorem placed (d : Nat) (r : List Nat) (j : Nat) (s : List Nat)
    (h : place d r = some (j,s)) :
    ∃ a x b, r = a ++ (d+x)::b ∧ j = a.length ∧ s = a ++ x::b := by
  induction r generalizing j s with
  | nil => simp [place] at h
  | cons y ys ih =>
    by_cases hy : d ≤ y
    · simp [place, hy] at h
      exact ⟨[], y-d, ys, by simp [Nat.add_sub_of_le hy], h.1.symm, h.2.symm⟩
    · cases hp : place d ys with
      | none => simp [place, hy, hp] at h
      | some p =>
        obtain ⟨k, zs⟩ := p
        simp [place, hy, hp] at h
        obtain ⟨a,x,b,ha,hk,hb⟩ := ih k zs hp
        exact ⟨y::a,x,b, by simp [ha], by simp [← h.1,hk], by simp [← h.2,hb]⟩

/-- The executable planner is sound even on non-universal denominations. -/
theorem sound (ds r i : List Nat) (h : route ds r = some i) : Route ds r i := by
  induction ds generalizing r i with
  | nil =>
    by_cases hz : r.sum = 0
    · simp [route,hz] at h
      subst i
      exact .done _ hz
    · simp [route,hz] at h
  | cons d ds ih =>
    cases hp : place d r with
    | none => simp [route,hp] at h
    | some p =>
      obtain ⟨j,s⟩ := p
      cases hr : route ds s with
      | none => simp [route,hp,hr] at h
      | some is =>
        simp [route,hp,hr] at h
        have tail := ih s is hr
        obtain ⟨a,x,b,rfl,rfl,rfl⟩ := placed d r j s hp
        subst i
        exact .give d a x b tail

/-- Total below or at a threshold, counting the entire size of eligible coins. -/
def small (t : Nat) (ds : List Nat) := (ds.map (fun d => if d ≤ t then d else 0)).sum

private theorem small_cons (t d : Nat) (ds : List Nat) :
    small t (d::ds) = (if d ≤ t then d else 0) + small t ds := by simp [small]

private theorem small_le (t : Nat) (ds : List Nat) : small t ds ≤ ds.sum := by
  induction ds with
  | nil => simp [small]
  | cons d ds ih => rw [small_cons, List.sum_cons]; split <;> omega

private theorem small_eq (t : Nat) (ds : List Nat) (h : ∀ d ∈ ds, d ≤ t) :
    small t ds = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [small_cons, ite_eq_left (h _ (by simp)), ih (fun a ha => h a (by simp [ha])), List.sum_cons]

/-- No set of tiny recipients can be paid from overly large denominations. -/
theorem Route.small_bound {ds r i : List Nat} (h : Route ds r i) (t : Nat) :
    small t r ≤ small t ds := by
  induction h with
  | done r zero => have := small_le t r; omega
  | give d a x b _ ih =>
    simp only [small, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
    split at ih <;> split <;> split <;> omega

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Any output ordering is allowed. Index recipients from zero. -/
def universal (n : Nat) (ds : List Nat) :=
  ∀ r : List Nat, r.length = n+1 → r.sum = ds.sum →
    ∃ es i, es.Perm ds ∧ Route es r i

/-- n small recipients can reserve up to n*t, leaving a last recipient
to absorb all that remains. -/
def covers (n : Nat) (ds : List Nat) :=
  ∀ t, min ds.sum (n*t) ≤ small t ds

def stress (t : Nat) : Nat → Nat → List Nat
  | 0, b => [b]
  | n+1, b => min b t :: stress t n (b-t)

private theorem stress_spec (t n b : Nat) :
    (stress t n b).length = n+1 ∧ (stress t n b).sum = b ∧
    min b (n*t) ≤ small t (stress t n b) := by
  induction n generalizing b with
  | zero => simp [stress]
  | succ n ih =>
    obtain ⟨hl,hs,hb⟩ := ih (b-t)
    rw [stress, small_cons, ite_eq_left (Nat.min_le_right _ _), List.length_cons,
      List.sum_cons, Nat.succ_mul, hl,hs]
    omega

theorem necessary (n : Nat) (ds : List Nat) (h : universal n ds) : covers n ds := by
  intro t
  obtain ⟨hl,hs,hb⟩ := stress_spec t n ds.sum
  obtain ⟨es,i,p,r⟩ := h _ hl hs
  have he : small t es = small t ds := sum_perm (p.map _)
  rw [← he]
  exact Nat.le_trans hb (r.small_bound t)

/-- The next denomination can exceed an even share of the smaller ones
by at most one. This inequality does not itself require sorted order. -/
theorem cut {n d : Nat} {ds : List Nat} (h : covers n (d::ds)) :
    n * (d - 1) ≤ ds.sum := by
  cases d with
  | zero => simp
  | succ d =>
    have ht := h d
    rw [small_cons, List.sum_cons] at ht
    simp only [Nat.not_succ_le_self, ↓reduceIte] at ht
    have := small_le d ds
    rw [Nat.add_sub_cancel]
    omega

private theorem tail {n d : Nat} {ds : List Nat}
    (h : covers n (d::ds)) (bound : ∀ x ∈ ds, x ≤ d) : covers n ds := by
  intro t
  by_cases hd : d ≤ t
  · rw [small_eq _ _ (fun x hx => Nat.le_trans (bound x hx) hd)]
    exact Nat.min_le_left _ _
  · specialize h t
    simp only [small_cons, hd, ↓reduceIte, List.sum_cons] at h
    omega

theorem extend {n d : Nat} {ds : List Nat} (h : covers n ds)
    (room : n*(d-1) ≤ ds.sum) : covers n (d::ds) := by
  intro t
  have ht := h t
  rw [small_cons, List.sum_cons]
  split
  · omega
  · have := Nat.mul_le_mul_left n (show t ≤ d-1 by omega)
    omega

private theorem no_room (d : Nat) (r : List Nat) (h : place d r = none) :
    r.sum ≤ r.length * (d-1) ∧ (0 < r.length → 0 < d) := by
  induction r with
  | nil => simp
  | cons x xs ih =>
    by_cases hd : d ≤ x
    · simp [place,hd] at h
    · have hn : place d xs = none := by simpa [place,hd] using h
      have := (ih hn).1
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega

theorem complete_sorted (n : Nat) (ds r : List Nat)
    (order : ds.Pairwise (· ≥ ·)) (h : covers n ds)
    (len : r.length = n+1) (bal : r.sum = ds.sum) :
    ∃ i, route ds r = some i := by
  induction ds generalizing r with
  | nil => simp [route,bal]
  | cons d ds ih =>
    obtain ⟨bound,ord⟩ := List.pairwise_cons.mp order
    cases hp : place d r with
    | none =>
      obtain ⟨le,hd⟩ := no_room d r hp
      have := hd (by omega)
      have := cut h
      rw [len,Nat.succ_mul] at le
      rw [List.sum_cons] at bal
      omega
    | some p =>
      obtain ⟨j,s⟩ := p
      have hs : s.length = n+1 ∧ s.sum = ds.sum := by
        obtain ⟨a,x,b,rfl,rfl,rfl⟩ := placed d r j s hp
        simp only [List.length_append,List.length_cons,List.sum_append,List.sum_cons] at *
        omega
      obtain ⟨i,hi⟩ := ih s ord (tail h bound) hs.1 hs.2
      exact ⟨j::i, by simp [route,hp,hi]⟩

def descending (ds : List Nat) := ds.mergeSort (fun x y => decide (x ≥ y))

private theorem ordered (ds : List Nat) : (descending ds).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≥ y))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) ds
  simpa [descending] using h

private theorem sorted_covers {n : Nat} {ds : List Nat} (h : covers n ds) :
    covers n (descending ds) := by
  intro t
  have perm : (descending ds).Perm ds := List.mergeSort_perm ..
  have he : small t (descending ds) = small t ds := sum_perm (perm.map _)
  rw [he, sum_perm perm]
  exact h t

theorem complete {n : Nat} {ds : List Nat} (h : covers n ds)
    (r : List Nat) (len : r.length = n+1) (bal : r.sum = ds.sum) :
    ∃ i, route (descending ds) r = some i ∧ Route (descending ds) r i := by
  have perm : (descending ds).Perm ds := List.mergeSort_perm ..
  obtain ⟨i,hi⟩ := complete_sorted n _ r (ordered ds) (sorted_covers h) len
    (bal.trans (sum_perm perm).symm)
  exact ⟨i,hi,sound _ _ i hi⟩

theorem criterion (n : Nat) (ds : List Nat) : universal n ds ↔ covers n ds := by
  constructor
  · exact necessary n ds
  · intro h r len bal
    obtain ⟨i,_,hi⟩ := complete h r len bal
    exact ⟨descending ds,i,List.mergeSort_perm ..,hi⟩

/-- Single linear pass over ascending denominations. -/
def checkFrom (n subtotal : Nat) : List Nat → Bool
  | [] => true
  | d :: rest => decide (n * (d-1) ≤ subtotal) && checkFrom n (subtotal+d) rest

def check (n : Nat) (ds : List Nat) := checkFrom n 0 (descending ds).reverse

private theorem check_append (n s : Nat) (ds : List Nat) (d : Nat) :
    checkFrom n s (ds ++ [d]) = (checkFrom n s ds && decide (n*(d-1) ≤ s+ds.sum)) := by
  induction ds generalizing s with
  | nil => simp [checkFrom]; rfl
  | cons e ds ih => simp [checkFrom, ih, Nat.add_assoc, Bool.and_assoc]; rfl

private theorem check_ordered (n : Nat) (ds : List Nat) (ord : ds.Pairwise (· ≥ ·)) :
    checkFrom n 0 ds.reverse = true ↔ covers n ds := by
  induction ds with
  | nil => simp [checkFrom, covers, small]
  | cons d ds ih =>
    obtain ⟨ge,order⟩ := List.pairwise_cons.mp ord
    rw [List.reverse_cons, check_append, Bool.and_eq_true, ih order, decide_eq_true_eq,
      Nat.zero_add,List.sum_reverse]
    exact ⟨fun ⟨a,b⟩ => extend a b, fun c => ⟨tail c ge,cut c⟩⟩

/-- The executable shape check is exact even though it never enumerates
an allocation, an ownership function or a full set of target demands. -/
theorem check_iff (n : Nat) (ds : List Nat) : check n ds = true ↔ universal n ds := by
  rw [check, check_ordered _ _ (ordered ds),criterion]
  refine ⟨fun h t => ?_,sorted_covers⟩
  have perm : (descending ds).Perm ds := List.mergeSort_perm ..
  have he : small t (descending ds) = small t ds := sum_perm (perm.map _)
  rw [← he, ← sum_perm perm]
  exact h t

/-- Maximum routable total with m outputs and n+1 recipients, n positive. -/
def capacity (n : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => capacity n m + (capacity n m / n + 1)

private theorem upper_sorted {n : Nat} (hn : 0 < n) (ds : List Nat)
    (ord : ds.Pairwise (· ≥ ·)) (h : covers n ds) :
    ds.sum ≤ capacity n ds.length := by
  induction ds with
  | nil => simp [capacity]
  | cons d ds ih =>
    obtain ⟨bound,order⟩ := List.pairwise_cons.mp ord
    have hi := ih order (tail h bound)
    have hd : d-1 ≤ ds.sum/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; exact cut h)
    have hm := Nat.div_le_div_right (c:=n) hi
    rw [List.sum_cons,List.length_cons,capacity]
    omega

theorem upper {n : Nat} (hn : 0 < n) (ds : List Nat) (h : universal n ds) :
    ds.sum ≤ capacity n ds.length := by
  have perm : (descending ds).Perm ds := List.mergeSort_perm ..
  have lim := upper_sorted hn _ (ordered ds) (sorted_covers (necessary _ _ h))
  rwa [sum_perm perm,perm.length_eq] at lim

/-- Use the smallest number of outputs that suffices within the given
budget. For non-extremal totals the last piece can be smaller than an
earlier one. Sort with 'descending' before calling 'route'. -/
def coins (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, b =>
    let p := capacity n m
    if b ≤ p then coins n m b
    else (b-p) :: coins n m p

theorem build (n m b : Nat) (h : b ≤ capacity n m) :
    (coins n m b).length ≤ m ∧ (coins n m b).sum = b ∧
    (∀ d ∈ coins n m b, 0 < d) ∧ covers n (coins n m b) := by
  induction m generalizing b with
  | zero =>
    have hb : b = 0 := by simpa [capacity] using h
    simp [coins,hb,covers,small]
  | succ m ih =>
    by_cases hb : b ≤ capacity n m
    · obtain ⟨hl,hs,hp,hc⟩ := ih b hb
      simp only [coins, hb, ↓reduceIte]
      exact ⟨by omega,hs,hp,hc⟩
    · obtain ⟨hl,hs,hp,hc⟩ := ih (capacity n m) (Nat.le_refl _)
      rw [capacity] at h
      simp only [coins,hb,↓reduceIte,List.length_cons,List.sum_cons]
      refine ⟨by omega,by omega,?_,extend hc ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|hd
        · omega
        · exact hp d hd
      · rw [hs]
        have hd : b - capacity n m - 1 ≤ capacity n m / n := by omega
        exact Nat.le_trans (Nat.mul_le_mul_left n hd) (Nat.mul_div_le ..)

private theorem monotone (n m l : Nat) (h : m ≤ l) : capacity n m ≤ capacity n l := by
  induction l with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ l ih =>
    by_cases hm : m ≤ l
    · rw [capacity]
      exact Nat.le_trans (ih hm) (Nat.le_add_right ..)
    · have : m = l+1 := by omega
      exact this ▸ Nat.le_refl _

theorem sharp {n : Nat} (hn : 0 < n) (m b : Nat) :
    (∃ ds : List Nat, ds.length ≤ m ∧ ds.sum = b ∧
      (∀ d ∈ ds, 0 < d) ∧ universal n ds) ↔ b ≤ capacity n m := by
  constructor
  · rintro ⟨ds,hl,rfl,_,h⟩
    exact Nat.le_trans (upper hn ds h) (monotone n _ _ hl)
  · intro h
    obtain ⟨hl,hs,hp,hc⟩ := build n m b h
    exact ⟨_,hl,hs,hp,(criterion ..).mpr hc⟩

theorem minimal {n : Nat} (hn : 0 < n) (m b : Nat) (ok : b ≤ capacity n m)
    (other : List Nat) (same : other.sum = b) (all : universal n other) :
    (coins n m b).length ≤ other.length := by
  have lim := upper hn other all
  rw [same] at lim
  induction m with
  | zero => simp [coins]
  | succ m ih =>
    by_cases bigger : other.length ≤ m
    · have fit := Nat.le_trans lim (monotone _ _ _ bigger)
      simpa [coins,fit] using ih fit
    · have bound := (build n (m+1) b ok).1
      omega

theorem binary (m : Nat) : capacity 1 m + 1 = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [capacity,Nat.div_one,Nat.pow_succ,← ih]
    omega

/-- A single two-payee routing command can choose any forwarded amount
between zero and b iff this output budget allows at least b+1 subsets. -/
theorem two_payees (m b : Nat) :
    (∃ ds : List Nat, ds.length ≤ m ∧ ds.sum = b ∧
      (∀ d ∈ ds, 0 < d) ∧ universal 1 ds) ↔ b+1 ≤ 2^m := by
  rw [sharp (by decide : 0 < 1), ← binary]
  omega

/-! ## Who can deduce another person's choice?

Take three recipients, with any number of idle recipients in addition.
Suppose each can see only the number of positive notes delivered to them
and their own total. Ignore timing, serials, sizes and all other parties.
Even this observation imposes a second capacity limit. -/

namespace Counts

/-- The recipient's total. Each entry of i labels one coin of ds. -/
def amount (j : Nat) : List Nat → List Nat → Nat
  | d::ds, k::i => (if k = j then d else 0) + amount j ds i
  | _, _ => 0

private theorem add_at (d j x : Nat) (a b : List Nat) :
    (a ++ (d+x)::b)[j]?.getD 0 =
    (if a.length = j then d else 0) + (a ++ x::b)[j]?.getD 0 := by
  induction a generalizing j with
  | nil => cases j <;> simp
  | cons y ys ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem amount_eq (j : Nat) {ds r i : List Nat} (h : Route ds r i) :
    amount j ds i = r[j]?.getD 0 := by
  induction h with
  | done r zero =>
    change 0 = r[j]?.getD 0
    induction r generalizing j with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons] at zero
      cases j with
      | zero => simp; omega
      | succ j => simpa using ih j (by omega)
  | give d a x b _ ih => rw [amount, ih, add_at]

/-- Omit zero padding before counting. Here ds lists only positive coins. -/
def positive (ds : List Nat) := ∀ d ∈ ds, 0 < d

private theorem amount_count (j : Nat) {ds r i : List Nat} (h : Route ds r i)
    (pos : positive ds) :
    i.count j ≤ amount j ds i ∧ (i.count j = 0 → amount j ds i = 0) := by
  induction h with
  | done => simp [amount]
  | give d a x b _ ih =>
    have hd := pos d (by simp)
    obtain ⟨le,eq⟩ := ih (fun y hy => pos y (by simp [hy]))
    simp only [List.count_cons, amount, beq_iff_eq]
    split <;> omega

private theorem tiny (j : Nat) {ds r i : List Nat} (h : Route ds r i)
    (pos : positive ds) (small : r[j]?.getD 0 ≤ 1) : i.count j = r[j]?.getD 0 := by
  have := amount_count j h pos
  rw [amount_eq j h] at this
  omega

def request (k a b c : Nat) : List Nat := a :: b :: c :: List.replicate k 0

private theorem total {ds i : List Nat} {k a b c : Nat}
    (h : Route ds (request k a b c) i) (pos : positive ds) :
    i.count 0 + i.count 1 + i.count 2 = ds.length := by
  have hs : ∀ j ∈ i, j ≤ 2 := by
    intro j hj
    have lo := List.count_pos_iff.mpr hj
    have hi := (amount_count j h pos).1
    rw [amount_eq j h] at hi
    match j with
    | 0 | 1 | 2 => omega
    | j+3 =>
      simp [request,List.getElem?_replicate] at hi
      split at hi <;> simp at hi <;> omega
  rw [← h.conservation.2]
  clear h
  induction i with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    have eq := ih (fun d hd => hs d (by simp [hd]))
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    match x with
    | 0 | 1 | 2 => simp; omega
    | _+3 => omega

/-- Finite rational laws. All requests use the same nonzero denominator.
The router can choose unrelated assignment distributions on each request. -/
structure Law (ds : List Nat) (k N : Nat) where
  choices : Nat → Nat → Nat → List (List Nat)
  size : ∀ a b c, a+b+c = ds.sum → (choices a b c).length = N
  valid : ∀ a b c, a+b+c = ds.sum → ∀ i ∈ choices a b c, Route ds (request k a b c) i

def count (j : Nat) (paths : List (List Nat)) : Nat := (paths.map (·.count j)).sum

variable {ds : List Nat} {k N : Nat} (p : Law ds k N)

private theorem totals (pos : positive ds) (a b c : Nat) (s : a+b+c = ds.sum) :
    count 0 (p.choices a b c) + count 1 (p.choices a b c) + count 2 (p.choices a b c)
      = N*ds.length := by
  have ok := p.valid a b c s
  conv => rhs; rw [← p.size a b c s]
  generalize p.choices a b c = paths at *
  induction paths with
  | nil => simp [count]
  | cons i is ih =>
    have sum := total (ok i (by simp)) pos
    have tail := ih (fun y hy => ok y (by simp [hy]))
    simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

private theorem tiny_count (pos : positive ds) (a b c j : Nat)
    (s : a+b+c = ds.sum) (small : (request k a b c)[j]?.getD 0 ≤ 1) :
    count j (p.choices a b c) = N * (request k a b c)[j]?.getD 0 := by
  have ok := p.valid a b c s
  conv => rhs; rw [← p.size a b c s]
  generalize p.choices a b c = paths at *
  induction paths with
  | nil => simp [count]
  | cons i is ih =>
    have eq := tiny j (ok i (by simp)) pos small
    have tail := ih (fun y hy => ok y (by simp [hy]))
    simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- Across all splits, changing other parties' demands moves the expected
number of my notes by at most delta/N. We require the bound for just the
first and third recipient. Reversing the pair gives the other direction. -/
def Budget (delta : Nat) : Prop :=
  ∀ a b c x y z : Nat, a+b+c = ds.sum → x+y+z = ds.sum →
    (a = x → count 0 (p.choices a b c) ≤ count 0 (p.choices x y z) + delta) ∧
    (c = z → count 2 (p.choices a b c) ≤ count 2 (p.choices x y z) + delta)

/-- If a holder with unchanged demand cannot tell much about other
holders' totals, every unit moved to a singleton must reappear as
roughly one new note when moved on to a larger holder. -/
private theorem growth (pos : positive ds) {delta : Nat} (h : Budget p delta)
    (a : Nat) (ha : a ≤ ds.sum) :
    N*a ≤ count 0 (p.choices a 0 (ds.sum - a)) + (a-1)*(delta+delta) := by
  induction a with
  | zero => simp
  | succ a ih =>
    cases a with
    | zero =>
      have t := tiny_count p pos 1 0 (ds.sum - 1) 0 (by omega) (by simp [request])
      simpa [request] using (Nat.le_of_eq t.symm)
    | succ d =>
      let a := d+1
      let c := ds.sum - (a+1)
      have large : a+1 + 0 + c = ds.sum := by unfold c a; omega
      have mid : a + 1 + c = ds.sum := by omega
      have low : a + 0 + (ds.sum - a) = ds.sum := by omega
      have h₀ := (h a 0 (ds.sum - a) a 1 c low mid).1 rfl
      have h₂ := (h (a+1) 0 c a 1 c large mid).2 rfl
      have t₁ := tiny_count p pos (a+1) 0 c 1 large (by simp [request])
      have t₂ := tiny_count p pos a 1 c 1 mid (by simp [request])
      simp only [request,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.getD_some,Nat.mul_zero,Nat.mul_one] at t₁ t₂
      have hL := totals p pos (a+1) 0 c large
      have hM := totals p pos a 1 c mid
      specialize ih (by omega)
      change N*a ≤ count 0 (p.choices a 0 (ds.sum - a)) + (d+1-1)*(delta+delta) at ih
      change N*(a+1) ≤ count 0 (p.choices (a+1) 0 c) + (d+1+1-1)*(delta+delta)
      rw [Nat.add_sub_cancel] at ih
      rw [Nat.mul_succ,Nat.add_sub_cancel,Nat.succ_mul]
      omega

/-- For B units in m positive slots with three or more recipients,
B − m ≤ 2 (B − 1) delta/N. No independence or deterministic routing
is assumed. Each slot may have any denomination. -/
theorem leakage (pos : positive ds) {delta : Nat} (h : Budget p delta) :
    N * ds.sum ≤ N * ds.length + (ds.sum-1) * (delta+delta) := by
  have g := growth p pos h ds.sum (Nat.le_refl _)
  rw [Nat.sub_self] at g
  have all := totals p pos ds.sum 0 0 (by simp)
  omega

theorem no_compression (nonempty : 0 < N) (pos : positive ds)
    (h : Budget p 0) : ds.sum ≤ ds.length := by
  have le := leakage p pos h
  simp only [Nat.add_zero,Nat.mul_zero] at le
  exact Nat.le_of_mul_le_mul_left le nonempty

private theorem units_min (h : positive ds) : ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have := ih (fun j hj => h j (by simp [hj]))
    rw [List.length_cons,List.sum_cons]
    omega

private theorem units_of_small (h : positive ds) (le : ds.sum ≤ ds.length) :
    ∀ d ∈ ds, d = 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have hh : positive ds := fun j hj => h j (by simp [hj])
    have := units_min hh
    rw [List.length_cons,List.sum_cons] at le
    exact List.forall_mem_cons.mpr ⟨by omega,ih hh (by omega)⟩

private theorem all_ones {r i : List Nat} (h : Route ds r i)
    (units : ∀ d ∈ ds, d = 1) (j : Nat) : i.count j = r[j]?.getD 0 := by
  rw [← amount_eq j h]
  induction h with
  | done => simp [amount]
  | give d a x b _ ih =>
    have hd := units d (by simp)
    have ht := ih (fun y hy => units y (by simp [hy]))
    simp only [List.count_cons,beq_iff_eq,amount,hd,ht]
    omega

private theorem counts_eq (units : ∀ d ∈ ds, d = 1) (j a b c : Nat)
    (valid : a+b+c = ds.sum) :
    count j (p.choices a b c) = N * (request k a b c)[j]?.getD 0 := by
  have h := p.valid a b c valid
  conv => rhs; rw [← p.size a b c valid]
  generalize p.choices a b c = paths at *
  induction paths with
  | nil => simp [count]
  | cons i is ih =>
    have eq := all_ones (h i (by simp)) units j
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- Unit denominations are necessary and sufficient for every recipient's
expected note count to be determined by their own total alone. For units the
count itself is deterministic. No statement about the rest of the transcript. -/
theorem exact_privacy (nonempty : 0 < N) (pos : positive ds) :
    Budget p 0 ↔ ∀ d ∈ ds, d = 1 := by
  refine ⟨fun ok => units_of_small pos (no_compression p nonempty pos ok),?_⟩
  intro units a b c x y z left right
  simp only [counts_eq p units 0 a b c left, counts_eq p units 2 a b c left,
    counts_eq p units 0 x y z right, counts_eq p units 2 x y z right]
  constructor <;> intro e <;> simp [request,e]

end Counts

/-- The noon fixture has two disposable slots behind the payer's change.
The route list maps descending denominations to zero-based recipient IDs. -/
theorem noon :
    descending (coins 1 2 3) = [2,1] ∧
    ((List.range 4).map fun q => route [2,1] [3-q,q]) =
      [some [0,0],some [0,1],some [1,0],some [1,1]] ∧
    universal 1 [2,1] ∧ ¬universal 2 [2,1] := by
  have sorted : descending [2,1] = [2,1] := List.mergeSort_of_pairwise (by decide)
  rw [← check_iff,← check_iff,check,check,show coins 1 2 3 = [2,1] by decide,sorted]
  decide

theorem three_payees :
    (List.range 7).map (capacity 2) = [0,1,2,4,7,11,17] ∧
    universal 2 [2,1,1] := by
  have sorted : descending [2,1,1] = [2,1,1] := List.mergeSort_of_pairwise (by decide)
  rw [← check_iff,check,sorted]
  decide

end Coordination.Denominations
