import PositionCross

/-!
From docs/notes, with an empty temporary directory D:
    lean +v4.37.0-rc2 -j2 -o "$D/PositionCross.olean" PositionCross.lean
    LEAN_PATH="$D" lean +v4.37.0-rc2 -j2 FillBoundary.lean

A single order statistic suffices for all ticket decisions. The boundary
is the first X ticket, or infinity when there is no X. Given its key
(limit, priority, frozen id), a query reads only its own ticket. The
reference sorting algorithm occurs only in the specification. A counted
index can supply the rank certificate. No privacy theorem: disclosing the
key can disclose the identity and class of a marginal participant.
-/
namespace PositionCross

def getsY (b : Book) (edge : Option Nat) (i : Nat) : Bool :=
  match edge with
  | none => true
  | some j => !(before b j i)

def boundaryPrice (b : Book) (tick : Nat) : Option Nat → Nat
  | none => tick
  | some j => (b j).limit

-- Without membership a nonexistent key in a gap can have the right
-- rank yet give the wrong price.
def Certified (b : Book) (ids : List Nat) (edge : Option Nat) : Prop :=
  (∀ j, edge = some j → j ∈ ids) ∧
  (ids.filter (getsY b edge)).length = bids b ids

private theorem split_at_edge {b : Book} {ids l r : List Nat}
    (hd : ids.Nodup) (hs : order b ids = l ++ r) :
    (order b ids).filter (getsY b r.head?) = l := by
  have ho := ordered b ids
  have hp : (order b ids).Perm ids := List.mergeSort_perm _ _
  have hn := hp.symm.nodup hd
  rw [hs] at ho hn ⊢
  cases r with
  | nil => simp [getsY]
  | cons j r =>
    have hl : l.filter (getsY b (some j)) = l := by
      apply List.filter_eq_self.mpr
      intro i hi
      have h := (List.pairwise_append.mp ho).2.2 i hi j (by simp)
      have ne := (List.pairwise_append.mp hn).2.2 i hi j (by simp)
      simp [getsY, before] at h ⊢
      omega
    have hr : (j :: r).filter (getsY b (some j)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [getsY, before]
      · have h := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 i hi
        simp [getsY, h]
    simp only [List.head?_cons, List.filter_append, hl, hr, List.append_nil]

-- Necessity and sufficiency for the actual price-setting ticket. Includes
-- an empty book, all bids, all asks and ties across or within classes.
theorem certified_iff {b : Book} {ids : List Nat} {edge : Option Nat}
    (hd : ids.Nodup) :
    Certified b ids edge ↔ (clear b ids).base.head? = edge := by
  have hp : (order b ids).Perm ids := List.mergeSort_perm _ _
  have hc : order b ids = (clear b ids).quote ++ (clear b ids).base := by simp [clear]
  constructor
  · rintro ⟨hm, hcount⟩
    have decomp : ∃ l r, order b ids = l ++ r ∧ r.head? = edge := by
      cases edge with
      | none => exact ⟨order b ids, [], by simp, rfl⟩
      | some j =>
        obtain ⟨l,r,h⟩ := List.append_of_mem (hp.mem_iff.mpr (hm j rfl))
        exact ⟨l,j :: r,h,rfl⟩
    obtain ⟨l,r,h,rfl⟩ := decomp
    rw [← (hp.filter _).length_eq, split_at_edge hd h] at hcount
    simp only [clear, h, List.drop_left' hcount]
  · rintro rfl
    constructor
    · intro j hj
      obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp hj
      apply (covers b ids).mem_iff.mp
      exact List.mem_append_right _ (by simp [hr])
    · rw [← (hp.filter _).length_eq, split_at_edge hd hc, (quantity b ids).1]

-- No prefix scan per query. This is an equality of ticket sets even if
-- the storage order is arbitrary.
theorem local_side {b : Book} {ids : List Nat} {edge : Option Nat} {i : Nat}
    (hd : ids.Nodup) (hc : Certified b ids edge) (hi : i ∈ ids) :
    getsY b edge i = true ↔ i ∈ (clear b ids).quote := by
  have hp : (order b ids).Perm ids := List.mergeSort_perm _ _
  have hm := hp.mem_iff.mpr hi
  have hs : order b ids = (clear b ids).quote ++ (clear b ids).base := by simp [clear]
  rw [← (certified_iff hd).mp hc, ← split_at_edge hd hs, List.mem_filter]
  simp [hm]

-- The same certificate drives payouts, trader retirement and the funded
-- side of each carried ticket. Use quoteY or baseY with this price.
theorem local_update {b : Book} {ids : List Nat} {edge : Option Nat} {i : Nat}
    (hd : ids.Nodup) (hc : Certified b ids edge) (hi : i ∈ ids) (tick : Nat) :
    let c := clear b ids
    let y := getsY b edge i
    boundaryPrice b tick edge = c.price b tick ∧
      c.update b i = { b i with bid := y } ∧
      (i ∈ c.next b ↔ carry b y i = true) := by
  dsimp only
  have hs : getsY b edge i = (clear b ids).quote.contains i := by
    apply Bool.eq_iff_iff.mpr
    simpa using local_side hd hc hi
  refine ⟨?_, by rw [hs]; rfl, ?_⟩
  · rw [← (certified_iff hd).mp hc]
    unfold Cut.price
    cases (clear b ids).base <;> rfl
  · rw [(rollover b ids hd).2 i]
    simp [hi, hs, carry, Cut.update]

-- Unfilled traders keep their original side. Reversing an LP changes
-- its side but never its priority. No carried key needs reinsertion.
theorem stable_key {b : Book} {ids : List Nat} {i : Nat}
    (hd : ids.Nodup) (hi : i ∈ (clear b ids).next b) :
    let s := (clear b ids).update b i
    s.limit = (b i).limit ∧ priority s = priority (b i) := by
  refine ⟨rfl, ?_⟩
  have hl : ((clear b ids).update b i).lp = (b i).lp := rfl
  rcases (((rollover b ids hd).2 i).mp hi).2 with h | h
  · simp [priority, hl, h]
  · simp [priority, hl, h]

-- The next call may add or remove arbitrary other tickets. For a survivor,
-- an actual trade occurs exactly on the difference of the two prefixes.
-- Keep both edges bound to their own books, since an edge may have left.
theorem churn {b b' : Book} {ids ids' : List Nat} {edge edge' : Option Nat} {i : Nat}
    (hd : ids.Nodup) (hc : Certified b ids edge)
    (hd' : ids'.Nodup) (hc' : Certified b' ids' edge')
    (survived : i ∈ (clear b ids).next b) (active : i ∈ ids')
    (funded : b' i = (clear b ids).update b i) :
    (b' i).bid ≠ ((clear b' ids').update b' i).bid ↔
      getsY b edge i ≠ getsY b' edge' i := by
  have hi := (((rollover b ids hd).2 i).mp survived).1
  have h : (b' i).bid = getsY b edge i := by
    rw [funded, (local_update hd hc hi 0).2.1]
  rw [(local_update hd' hc' active 0).2.1]
  exact iff_of_eq (congrArg (fun y => y ≠ getsY b' edge' i) h)

-- Same roster, sides, price and multiset of (limit,side,role). Exchanging
-- the limits of asks 0 and 2 changes whether ask 1 sells at the tie.
private def exampleBook (swap : Bool) : Book
  | 0 => ⟨if swap then 2 else 1, false, false⟩
  | 1 => ⟨1, false, false⟩
  | 2 => ⟨if swap then 1 else 2, false, false⟩
  | _ => ⟨3, true, false⟩

#guard
  let a := clear (exampleBook false) [0,1,2,3]
  let b := clear (exampleBook true) [0,1,2,3]
  a.price (exampleBook false) 3 = 1 ∧ b.price (exampleBook true) 3 = 1 ∧
  a.base.head? = some 1 ∧ b.base.head? = some 2 ∧
  a.quote = [0] ∧ b.quote = [1]

-- Any two old survivors that entered the next call on opposite sides
-- were already in order. They cannot both reverse, even across classes.
theorem no_opposed_survivors {b b' : Book} {ids ids' : List Nat} {i j : Nat}
    (hd : ids.Nodup)
    (si : i ∈ (clear b ids).next b) (sj : j ∈ (clear b ids).next b)
    (fi : b' i = (clear b ids).update b i) (fj : b' j = (clear b ids).update b j)
    (ai : i ∈ ids')
    (yi : (b' i).bid = true) (xj : (b' j).bid = false)
    (xi : ((clear b' ids').update b' i).bid = false)
    (yj : ((clear b' ids').update b' j).bid = true) : False := by
  have ord (book : Book) (xs : List Nat) (u v : Nat) (hv : v ∈ xs)
      (hu' : ((clear book xs).update book u).bid = true)
      (hv' : ((clear book xs).update book v).bid = false) :
      before book u v = true := by
    simp [Cut.update] at hu' hv'
    have hx := List.mem_append.mp ((covers book xs).mem_iff.mpr hv)
    have ho := ordered book xs
    rw [show order book xs = (clear book xs).quote ++ (clear book xs).base by simp [clear]] at ho
    exact (List.pairwise_append.mp ho).2.2 u hu' v (hx.resolve_left hv')
  have h' := ord b' ids' j i ai yj xi
  rw [fi] at yi
  rw [fj] at xj
  have h := ord b ids i j (((rollover b ids hd).2 j).mp sj).1 yi xj
  have ne : i ≠ j := by rintro rfl; simp [yi] at xj
  simp only [before, decide_eq_true_eq, fi, fj, (stable_key hd si).1, (stable_key hd si).2,
    (stable_key hd sj).1, (stable_key hd sj).2] at h h'
  omega

private theorem count_up (a z : Book) (xs : List Nat)
    (h : ∀ i ∈ xs, (a i).bid = true → (z i).bid = true) :
    bids a xs + (xs.filter fun i => (a i).bid != (z i).bid).length = bids z xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have t := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have f := h i (by simp)
    cases ha : (a i).bid <;> cases hz : (z i).bid <;>
      simp [bids, ha, hz] at f t ⊢ <;> omega

-- After any removals, m newly active unit tickets can move at most m
-- surviving units. In particular, absent arrivals the call is idle.
theorem churn_bound {b b' : Book} {ids kept added : List Nat} (hd : ids.Nodup)
    (hd' : (kept ++ added).Nodup)
    (hs : ∀ i ∈ kept, i ∈ (clear b ids).next b)
    (hf : ∀ i ∈ kept, b' i = (clear b ids).update b i) :
    let z := (clear b' (kept ++ added)).update b'
    (kept.filter fun i => (b' i).bid != (z i).bid).length ≤ added.length := by
  let c := clear b' (kept ++ added)
  let z := c.update b'
  have hp : (c.quote ++ c.base).Perm (kept ++ added) := covers b' _
  have hn := hp.symm.nodup hd'
  have hq : c.quote.filter (fun i => (z i).bid) = c.quote :=
    List.filter_eq_self.mpr (by intro i hi; simp [z, Cut.update, hi])
  have hx : c.base.filter (fun i => (z i).bid) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hm : i ∉ c.quote := fun hm => (List.pairwise_append.mp hn).2.2 i hm i hi rfl
    simp [z, Cut.update, hm]
  have htotal : bids z kept + bids z added = bids b' kept + bids b' added := by
    have eq := (hp.filter (fun i => (z i).bid)).length_eq
    rw [List.filter_append, hq, hx, List.append_nil, List.filter_append, List.length_append] at eq
    have q : c.quote.length = bids b' (kept ++ added) := (quantity b' _).1
    rw [q] at eq
    simpa [bids] using eq.symm
  have h1 : bids z added ≤ added.length := List.length_filter_le _ _
  have h2 : bids b' added ≤ added.length := List.length_filter_le _ _
  change (kept.filter fun i => (b' i).bid != (z i).bid).length ≤ added.length
  by_cases up : ∀ i ∈ kept, (b' i).bid = true → (z i).bid = true
  · have := count_up b' z kept up
    omega
  · have down : ∀ j ∈ kept, (z j).bid = true → (b' j).bid = true := by
      intro j hj yj
      cases xj : (b' j).bid with
      | true => rfl
      | false =>
        exfalso
        apply up
        intro i hi yi
        cases xi : (z i).bid with
        | true => rfl
        | false =>
          exact (no_opposed_survivors (b' := b') hd (hs i hi) (hs j hj) (hf i hi)
            (hf j hj) (List.mem_append_left added hi) yi xj xi yj).elim
    have h := count_up z b' kept down
    rw [show (fun i => (z i).bid != (b' i).bid) = (fun i => (b' i).bid != (z i).bid) by
      funext i; cases (z i).bid <;> cases (b' i).bid <;> rfl] at h
    omega

end PositionCross
