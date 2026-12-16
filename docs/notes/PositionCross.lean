/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/PositionCross.lean

A call auction over one frozen, funded population. Each ticket identifies
one unit. A bid holds its limit in Y, an ask holds one X. LP edges are
reversible positions of the same shape. Initial LP bids are the sold
prefix of the ladder. Traders may submit several tickets with independent
partial fills. At equal limits the Y side takes trader asks first, LP
edges next, trader bids last. Smaller ticket numbers go to Y first within
a class, so larger ticket numbers get X first among tied trader bids.
Ticket numbers must be assigned before the batch can be reordered.

The internal cut and its price need never be sent to LPs. This is the
economics only. Admission must ensure distinct tickets, a binding book,
the stated escrow per ticket and once-only use of trader fills.
-/
namespace PositionCross

structure Slot where
  limit : Nat
  bid : Bool
  lp : Bool
  deriving Repr

abbrev Book := Nat → Slot

def total (f : Nat → Nat) (ids : List Nat) := (ids.map f).sum

private theorem join (f : Nat → Nat) (l r : List Nat) :
    total f (l ++ r) = total f l + total f r := by simp [total]

private theorem perm {l r : List Nat} (h : l.Perm r) (f : Nat → Nat) :
    total f l = total f r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [total] at ih ⊢; exact ih
  | swap a b l => simp [total]; omega
  | trans _ _ i j => exact i.trans j

-- Both LP directions have the same priority. Otherwise an LP ask could
-- displace a funded LP bid with the same limit even in an idle market.
def priority (s : Slot) : Nat := if s.lp then 1 else if s.bid then 2 else 0

def before (b : Book) (i j : Nat) : Bool :=
  decide ((b i).limit < (b j).limit ∨ ((b i).limit = (b j).limit ∧
    (priority (b i) < priority (b j) ∨
      (priority (b i) = priority (b j) ∧ i ≤ j))))

def order (b : Book) (ids : List Nat) := ids.mergeSort (before b)

theorem ordered (b : Book) (ids : List Nat) :
    (order b ids).Pairwise (fun i j => before b i j = true) := by
  apply List.pairwise_mergeSort
  · intro i j k; simp [before]; omega
  · intro i j; simp [before]; omega

theorem canonical (b : Book) {l r : List Nat} (h : l.Perm r) :
    order b l = order b r := by
  apply List.Perm.eq_of_pairwise _ (ordered b l) (ordered b r)
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
  · intro i j _ _; simp [before]; omega

def bids (b : Book) (ids : List Nat) := (ids.filter (fun i => (b i).bid)).length

structure Cut where
  quote : List Nat
  base : List Nat
  deriving Repr, DecidableEq

def clear (b : Book) (ids : List Nat) : Cut :=
  let xs := order b ids
  let k := bids b ids
  ⟨xs.take k, xs.drop k⟩

theorem order_independent (b : Book) {l r : List Nat} (h : l.Perm r) :
    clear b l = clear b r := by
  have he : bids b l = bids b r := (h.filter _).length_eq
  simp [clear, canonical b h, he]

theorem covers (b : Book) (ids : List Nat) :
    ((clear b ids).quote ++ (clear b ids).base).Perm ids := by
  simp only [clear, List.take_append_drop]
  exact List.mergeSort_perm _ _

theorem quantity (b : Book) (ids : List Nat) :
    (clear b ids).quote.length = bids b ids ∧
    (clear b ids).base.length = ids.length - bids b ids := by
  have h : (order b ids).length = ids.length := (List.mergeSort_perm _ _).length_eq
  have hb : bids b ids ≤ ids.length := List.length_filter_le _ _
  simp [clear, h, Nat.min_eq_left hb]

-- Lowest limit of a final X holder. With no X there is no trade.
def Cut.price (c : Cut) (b : Book) (tick : Nat) := match c.base with
  | i :: _ => (b i).limit
  | [] => tick

def Bounded (b : Book) (ids : List Nat) (tick : Nat) :=
  ∀ i ∈ ids, (b i).limit ≤ tick

def Supports (b : Book) (c : Cut) (p : Nat) : Prop :=
  (∀ i ∈ c.quote, (b i).limit ≤ p) ∧ (∀ i ∈ c.base, p ≤ (b i).limit)

theorem supports (b : Book) (ids : List Nat) (tick : Nat) (hb : Bounded b ids tick) :
    Supports b (clear b ids) ((clear b ids).price b tick) := by
  generalize hc : clear b ids = c
  have ho : (c.quote ++ c.base).Pairwise (fun i j => (b i).limit ≤ (b j).limit) := by
    rw [← hc]
    simp only [clear, List.take_append_drop]
    exact (ordered b ids).imp (by intro i j; simp [before]; omega)
  have hq : ∀ i ∈ c.quote, (b i).limit ≤ tick := by
    rw [← hc]
    intro i hi
    exact hb i ((covers b ids).mem_iff.mp (List.mem_append_left _ hi))
  clear hc
  cases c with
  | mk q x =>
    cases x with
    | nil => exact ⟨hq, by simp⟩
    | cons i x =>
      obtain ⟨_,hr,hx⟩ := List.pairwise_append.mp ho
      refine ⟨fun j hj => hx j hj i (by simp), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp hr).1 j hj

-- Project to the LP ladder (or any single owner's preordered tickets).
theorem prefix_rule (b : Book) (ids : List Nat) (keep : Nat → Bool) :
    let c := clear b ids
    ((order b ids).filter keep).take (c.quote.filter keep).length =
      c.quote.filter keep := by
  have h : order b ids = (clear b ids).quote ++ (clear b ids).base := by
    simp [clear]
  dsimp only
  rw [h, List.filter_append, List.take_left]

def value (b : Book) (i : Nat) := (b i).limit

-- Each quote ticket contributes at most its limit to the capped sum.
-- Each base ticket contributes at most p. At the chosen cut both bind.
private theorem bound (b : Book) (p : Nat) (q x : List Nat) :
    total (fun i => min (value b i) p) (q ++ x) ≤
      total (value b) q + p * x.length := by
  rw [join]
  apply Nat.add_le_add
  · induction q with
    | nil => exact Nat.le_refl _
    | cons i q ih =>
      simp only [total, List.map_cons, List.sum_cons] at *
      exact Nat.add_le_add (Nat.min_le_left _ _) ih
  · induction x with
    | nil => simp [total]
    | cons i x ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons,
        Nat.mul_succ] at ih ⊢
      have := Nat.min_le_right (value b i) p
      omega

private theorem tight {b : Book} {c : Cut} {p : Nat} (h : Supports b c p) :
    total (fun i => min (value b i) p) (c.quote ++ c.base) =
      total (value b) c.quote + p * c.base.length := by
  rw [join]
  congr 1
  · unfold total
    congr 1
    exact List.map_congr_left fun i hi => Nat.min_eq_left (h.1 i hi)
  · have hx := h.2
    generalize c.base = x at hx ⊢
    induction x with
    | nil => simp [total]
    | cons i x ih =>
      have ih' := ih fun j hj => hx j (List.mem_cons_of_mem _ hj)
      have he : min (value b i) p = p := Nat.min_eq_right (hx i (by simp))
      simp only [total, List.map_cons, List.sum_cons, he, List.length_cons,
        Nat.mul_succ] at ih' ⊢
      omega

-- Maximize reported value of the X allocation among all partitions
-- respecting aggregate inventory, even those ignoring owner prefixes.
theorem welfare (b : Book) (ids q x : List Nat) (h : (q ++ x).Perm ids)
    (n : x.length = ids.length - bids b ids) (tick : Nat) (hb : Bounded b ids tick) :
    total (value b) x ≤ total (value b) (clear b ids).base := by
  have hp := (covers b ids).trans h.symm
  have he := perm hp (value b)
  rw [join, join] at he
  have hu := bound b ((clear b ids).price b tick) q x
  rw [← perm hp, tight (supports b ids tick hb), (quantity b ids).2, n] at hu
  omega

-- A conditional bid is escrowed up to its limit. A firm delivery
-- obligation would already own X and cannot be rationed as a bid.
def escrow (b : Book) (i : Nat) := if (b i).bid then (b i).limit else 0

-- Every final quote ticket gets this Y and no X. An unfilled bid keeps
-- its deposit. A filled seller receives the price, except for LP edges.
def quoteY (b : Book) (p i : Nat) :=
  if (b i).bid || (b i).lp then (b i).limit else p

-- Every final base ticket gets this Y plus one X. A filled trader gets
-- unused escrow back. A reversed LP edge returns all of its Y to trade.
def baseY (b : Book) (p i : Nat) :=
  if (b i).bid && !(b i).lp then (b i).limit - p else 0

def sellSpread (b : Book) (p i : Nat) :=
  if (b i).lp && !(b i).bid then p - (b i).limit else 0

def buySpread (b : Book) (p i : Nat) :=
  if (b i).lp && (b i).bid then (b i).limit - p else 0

def Cut.reserve (c : Cut) (b : Book) (tick : Nat) :=
  total (sellSpread b (c.price b tick)) c.quote + total (buySpread b (c.price b tick)) c.base

private theorem local_budget (b : Book) (p : Nat) (xs : List Nat) (q : Bool)
    (h : ∀ i ∈ xs, if q then (b i).limit ≤ p else p ≤ (b i).limit) :
    total (escrow b) xs + (if q then p * xs.length else 0) =
      total (if q then quoteY b p else baseY b p) xs +
      total (if q then sellSpread b p else buySpread b p) xs + p * bids b xs := by
  induction xs with
  | nil => simp [total, bids]
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases q <;> cases hb : (b i).bid <;> cases hl : (b i).lp <;>
      simp [total, bids, Nat.mul_succ, escrow, quoteY, baseY, sellSpread, buySpread,
        hb, hl] at ht hi ⊢ <;> omega

-- The X equality is quantity. No Y enters from outside and the
-- separately accounted spread is always nonnegative.
theorem budget (b : Book) (ids : List Nat) (tick : Nat) (hb : Bounded b ids tick) :
    let c := clear b ids
    total (escrow b) ids =
      total (quoteY b (c.price b tick)) c.quote + total (baseY b (c.price b tick)) c.base +
      c.reserve b tick := by
  dsimp only [Cut.reserve]
  have hp := covers b ids
  have he := perm hp (escrow b)
  rw [join] at he
  have hk : bids b (clear b ids).quote + bids b (clear b ids).base = bids b ids := by
    unfold bids
    rw [← List.length_append, ← List.filter_append]
    exact (hp.filter _).length_eq
  have h := supports b ids tick hb
  have hq := local_budget b _ _ true h.1
  have hx := local_budget b _ _ false h.2
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, (quantity b ids).1] at hq hx
  have hm := congrArg (fun k => (clear b ids).price b tick * k) hk
  simp only [Nat.mul_add] at hm
  omega

-- An unfilled trader can keep its reservation for another epoch. A
-- filled trader is retired. Every LP edge rolls to its new funded side.
def carry (b : Book) (nowBid : Bool) (i : Nat) : Bool :=
  (b i).lp || ((b i).bid == nowBid)

def Cut.next (c : Cut) (b : Book) : List Nat :=
  c.quote.filter (carry b true) ++ c.base.filter (carry b false)

def Cut.update (c : Cut) (b : Book) : Book :=
  fun i => { b i with bid := c.quote.contains i }

theorem carried_quote {b : Book} {c : Cut} {i : Nat} (hi : i ∈ c.quote)
    (hc : carry b true i = true) (p : Nat) :
    i ∈ c.next b ∧ (c.update b i).bid = true ∧
    escrow (c.update b) i = quoteY b p i := by
  have he : (b i).bid = true ∨ (b i).lp = true := by
    simp [carry] at hc
    exact hc.symm
  refine ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hi, hc⟩), ?_, ?_⟩
  · simp [Cut.update, hi]
  · simp [escrow, Cut.update, quoteY, hi, he]

theorem carried_base {b : Book} {c : Cut} {i : Nat} (hi : i ∈ c.base)
    (hd : (c.quote ++ c.base).Nodup) (hc : carry b false i = true) (p : Nat) :
    i ∈ c.next b ∧ (c.update b i).bid = false ∧ baseY b p i = 0 := by
  have hn : i ∉ c.quote := fun h => (List.pairwise_append.mp hd).2.2 i h i hi rfl
  refine ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨hi, hc⟩), ?_, ?_⟩
  · simp [Cut.update, hn]
  · cases hb : (b i).bid <;> cases hl : (b i).lp <;> simp [carry, baseY, hb, hl] at hc ⊢

-- No ticket is manufactured by rolling the book. All LP edges persist.
-- Conditional trader units persist exactly when they did not trade.
theorem rollover (b : Book) (ids : List Nat) (hd : ids.Nodup) :
    let c := clear b ids
    (c.next b).Nodup ∧ ∀ i, i ∈ c.next b ↔
      i ∈ ids ∧ ((b i).lp = true ∨ (b i).bid = (c.update b i).bid) := by
  dsimp only
  have hp := covers b ids
  have hn := hp.symm.nodup hd
  refine ⟨hn.sublist (List.filter_sublist.append List.filter_sublist), ?_⟩
  intro i
  rw [← hp.mem_iff]
  by_cases h : i ∈ (clear b ids).quote
  · have hx : i ∉ (clear b ids).base := fun hi =>
      (List.pairwise_append.mp hn).2.2 i h i hi rfl
    simp [Cut.next, Cut.update, carry, h, hx]
  · simp [Cut.next, Cut.update, carry, h]

private theorem across {b : Book} {ids : List Nat} {i j : Nat}
    (hi : i ∈ (clear b ids).quote) (hj : j ∈ (clear b ids).base) :
    before b i j = true := by
  have h : ((clear b ids).quote ++ (clear b ids).base).Pairwise
      (fun i j => before b i j = true) := by
    simp only [clear, List.take_append_drop]
    exact ordered b ids
  exact (List.pairwise_append.mp h).2.2 i hi j hj

-- If a bid and ask both went unfilled and either was a trader,
-- their limits were strictly incompatible. This includes each case
-- of trader against LP. An equal-price trader cross cannot be missed.
theorem uncrossed {b : Book} {ids : List Nat} {i j : Nat}
    (hi : i ∈ (clear b ids).quote) (hj : j ∈ (clear b ids).base)
    (hb : (b i).bid = true) (ha : (b j).bid = false)
    (ht : (b i).lp = false ∨ (b j).lp = false) :
    (b i).limit < (b j).limit := by
  have h := across hi hj
  cases li : (b i).lp <;> cases lj : (b j).lp <;>
    simp [before, priority, li, lj, hb, ha] at ht h <;> assumption

-- In a ladder funded at a prefix, each sold LP edge precedes every
-- unsold edge (including ties). No clearing can reverse a sold edge
-- and simultaneously sell an unsold one.
theorem no_lp_churn {b : Book} {ids : List Nat} {i j : Nat}
    (li : (b i).lp = true) (lj : (b j).lp = true)
    (hb : (b i).bid = true) (ha : (b j).bid = false)
    (funded : (b i).limit < (b j).limit ∨ ((b i).limit = (b j).limit ∧ i ≤ j)) :
    ¬ (i ∈ (clear b ids).base ∧ j ∈ (clear b ids).quote) := by
  rintro ⟨hi, hj⟩
  have ne : i ≠ j := by rintro rfl; simp [hb] at ha
  have h := across hj hi
  simp [before, priority, li, lj] at h
  omega

-- Three LP edges at 2, 4 and 8 with just 2 initially sold. Two traders
-- buy, one sells and one low bid remains open. One LP edge crosses.
private def fixture : Book
  | 0 => ⟨2, true, true⟩
  | 1 => ⟨4, false, true⟩
  | 2 => ⟨8, false, true⟩
  | 3 => ⟨9, true, false⟩
  | 4 => ⟨7, true, false⟩
  | 5 => ⟨3, false, false⟩
  | _ => ⟨1, true, false⟩

private def first := clear fixture [0,1,2,3,4,5,6]

-- At 7, quote outputs are 1+2+7+4 and the buyer at 9 keeps 2.
-- Reserve takes 7−4. Together this accounts for the initial 19 Y.
#guard
    first = ⟨[6,0,5,1], [4,2,3]⟩ ∧ first.price fixture 12 = 7 ∧
    first.quote.map (quoteY fixture 7) = [1,2,7,4] ∧
    first.base.map (baseY fixture 7) = [0,0,2] ∧
    first.reserve fixture 12 = 3 ∧ first.next fixture = [6,0,1,2]

-- A new trader sells a unit at the next call. The edge at 4 reverses.
private def secondBook : Book
  | 7 => ⟨3, false, false⟩
  | i => first.update fixture i

private def second := clear secondBook (7 :: first.next fixture)

#guard second = ⟨[6,0,7], [1,2]⟩ ∧ second.price secondBook 12 = 4 ∧
    second.next secondBook = [6,0,1,2] ∧
    (second.update secondBook 1).bid = false

-- The bid has both the lower ticket number and the first submission.
-- It must still cross the equal-price ask. Balanced trader flow leaves
-- the tied LP edges in their original states in both input orders.
private def tied : Book
  | 1 => ⟨1, true, true⟩
  | 2 => ⟨1, false, true⟩
  | 3 => ⟨1, false, false⟩
  | _ => ⟨1, true, false⟩

#guard clear tied [0,3] = ⟨[3], [0]⟩ ∧ (clear tied [0,3]).next tied = []
#guard clear tied [3,0] = clear tied [0,3]
#guard clear tied [2,1] = ⟨[1], [2]⟩
#guard clear tied [0,1,2,3] = ⟨[3,1], [2,0]⟩ ∧
    clear tied [3,2,1,0] = clear tied [0,1,2,3] ∧
    (clear tied [0,1,2,3]).next tied = [1,2]
#guard clear fixture [8,9] = ⟨[8,9], []⟩ ∧
    (clear fixture [9,8]).price fixture 12 = 12 ∧
    (clear fixture []).price fixture 12 = 12

#eval (first, first.price fixture 12, first.reserve fixture 12, first.next fixture)
#eval (second, second.price secondBook 12, second.reserve secondBook 12, second.next secondBook)

-- The full inclusive rank in the original list determines the sorted cut.
theorem by_rank {b : Book} {ids : List Nat} {i : Nat}
    (hd : ids.Nodup) (hi : i ∈ ids) :
    i ∈ (clear b ids).quote ↔
      (ids.filter (fun j => before b j i)).length ≤ bids b ids := by
  have hp := covers b ids
  have hn := hp.symm.nodup hd
  rw [← (hp.filter (fun j => before b j i)).length_eq, List.filter_append,
    List.length_append, ← (quantity b ids).1]
  constructor
  · intro h
    have he : (clear b ids).base.filter (fun j => before b j i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj hij
      have hji := across h hj
      have hne := (List.pairwise_append.mp hn).2.2 i h j hj
      simp [before] at hij hji
      omega
    rw [he, List.length_nil, Nat.add_zero]
    exact List.length_filter_le _ _
  · intro h
    rcases List.mem_append.mp (hp.mem_iff.mpr hi) with hq | hx
    · exact hq
    have he : (clear b ids).quote.filter (fun j => before b j i) =
        (clear b ids).quote := List.filter_eq_self.mpr fun j hj => across hj hx
    have hm : i ∈ (clear b ids).base.filter (fun j => before b j i) :=
      List.mem_filter.mpr ⟨hx, by simp [before]⟩
    have := List.length_pos_of_mem hm
    rw [he] at h
    omega

def below (b : Book) (ids : List Nat) (p : Nat) :=
  (ids.filter fun j => decide ((b j).limit < p)).length

-- At p count all earlier priority classes plus the inclusive prefix
-- within this row's class, as in the three scans in epoch-mpc/positions.py.
def through (b : Book) (ids : List Nat) (p i : Nat) :=
  (ids.filter fun j => decide ((b j).limit = p ∧
    (priority (b j) < priority (b i) ∨
      (priority (b j) = priority (b i) ∧ j ≤ i)))).length

private theorem split_rank (b : Book) (ids : List Nat) (i : Nat) :
    (ids.filter (fun j => before b j i)).length =
      below b ids (b i).limit + through b ids (b i).limit i := by
  unfold below through
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    simp only [List.filter_cons, before, decide_eq_true_eq] at ih ⊢
    repeat' split
    all_goals (try simp only [List.length_cons]) <;> omega

-- Active rows only, with exact arithmetic. The three scans implement
-- this rule without having to sort the rows or reveal the boundary class.
theorem scan_cut {b : Book} {ids : List Nat} {i : Nat}
    (hd : ids.Nodup) (hi : i ∈ ids) (tick : Nat) (hb : Bounded b ids tick) :
    let p := (clear b ids).price b tick
    i ∈ (clear b ids).quote ↔ (b i).limit < p ∨
      ((b i).limit = p ∧ below b ids p + through b ids p i ≤ bids b ids) := by
  dsimp only
  have hs := supports b ids tick hb
  have hr := by_rank (b := b) hd hi
  rw [split_rank] at hr
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le (hs.1 i h) with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq, eq ▸ (hr.mp h)⟩
  · rintro (lt | ⟨eq, rank⟩)
    · rcases List.mem_append.mp ((covers b ids).mem_iff.mpr hi) with h | h
      · exact h
      · have := hs.2 i h; omega
    · rw [eq] at hr
      exact hr.mpr rank

end PositionCross
