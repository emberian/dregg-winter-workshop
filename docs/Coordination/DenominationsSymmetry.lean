import Coordination.DenominationsGeneral

/-! # Relabelling recipients and reordering parts

An assignment pays a demand vector exactly when the parts of each recipient have
the requested sum. Averaging a rule over all relabellings of the recipients does
not increase its variation. The averaged expected count depends on the demand
vector only up to order. -/
namespace Coordination.Denominations.Minimax
open OrderedField

/-- The entry at `k`, zero past the end. -/
def at' (x : List Nat) (k : Nat) : Nat := x[k]?.getD 0

theorem route_iff {ds x i : List Nat} : Route ds x i ↔
    i.length = ds.length ∧ (∀ j ∈ i, j < x.length) ∧ ∀ j : Nat, Counts.amount j ds i = x[j]?.getD 0 := by
  constructor
  · intro h
    exact ⟨h.conservation.2, (mem_words.mp h.mem_words).2, fun j => Counts.amount_eq j h⟩
  · rintro ⟨len,lt,eq⟩
    induction ds generalizing x i with
    | nil =>
      have : i = [] := by simpa using len
      subst this
      refine .done _ (List.sum_eq_zero_iff_forall_eq_nat.mpr fun a ha => ?_)
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
      have := eq j
      simpa [Counts.amount, List.getElem?_eq_getElem hj] using this.symm
    | cons d ds ih =>
      cases i with
      | nil => simp at len
      | cons k i =>
        have hk := lt k (by simp)
        have ek := eq k
        rw [Counts.amount, ite_eq_left rfl, List.getElem?_eq_getElem hk, Option.getD_some] at ek
        have split : x = x.take k ++ (d + (x[k]-d)) :: x.drop (k+1) := by
          rw [Nat.add_sub_of_le (by omega)]
          simp
        have tl : (x.take k).length = k := by simp; omega
        have rest := ih (x := x.take k ++ (x[k]-d) :: x.drop (k+1)) (i := i) (by simpa using len)
          (fun j hj => by
            have := lt j (by simp [hj])
            simp; omega)
          (fun j => by
            have e := eq j
            rw [Counts.amount] at e
            by_cases h : k = j
            · subst h
              rw [ite_eq_left rfl, List.getElem?_eq_getElem hk, Option.getD_some] at e
              rw [List.getElem?_append_right (by omega), tl, Nat.sub_self, List.getElem?_cons_zero,
                Option.getD_some]
              omega
            · rw [ite_eq_right h, Nat.zero_add] at e
              rw [e]
              by_cases l : j < k
              · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt l]
              · rw [List.getElem?_append_right (by omega), tl, show j-k = (j-(k+1))+1 by omega,
                  List.getElem?_cons_succ, List.getElem?_drop, show k+1+(j-(k+1)) = j by omega])
        have g := Route.give d (x.take k) (x[k]-d) (x.drop (k+1)) rest
        rwa [tl, ← split] at g

/-- A permutation of the parts carries each assignment to one with the same counts. -/
theorem _root_.Coordination.Denominations.Route.reorder {ds es x i : List Nat} (perm : ds.Perm es) (h : Route ds x i) :
    ∃ i', Route es x i' ∧ i'.Perm i := by
  obtain ⟨len,lt,eq⟩ := route_iff.mp h
  have key : ∃ i' : List Nat, i'.length = es.length ∧ i'.Perm i ∧
      ∀ j, Counts.amount j es i' = Counts.amount j ds i := by
    clear h lt eq
    induction perm generalizing i with
    | nil => exact ⟨i,len,.refl _,fun _ => rfl⟩
    | cons d _ ih =>
      cases i with
      | nil => simp at len
      | cons k i =>
        obtain ⟨i',l,p,e⟩ := ih (by simpa using len)
        exact ⟨k::i',by simp [l],p.cons k,fun j => by simp only [Counts.amount, e]⟩
    | swap d e ds =>
      rcases i with _ | ⟨k,_ | ⟨l,i⟩⟩ <;> simp at len
      exact ⟨l::k::i,by simp [len],.swap ..,fun j => by simp only [Counts.amount]; omega⟩
    | trans _ _ h₁ h₂ =>
      obtain ⟨a,la,pa,ea⟩ := h₁ len
      obtain ⟨b,lb,pb,eb⟩ := h₂ la
      exact ⟨b,lb,pb.trans pa,fun j => (eb j).trans (ea j)⟩
  obtain ⟨i',l,p,e⟩ := key
  exact ⟨i',route_iff.mpr ⟨l,fun j hj => lt j (p.mem_iff.mp hj),fun j => (e j).trans (eq j)⟩,p⟩

/-- A rule for some parts gives one with the same expected counts for any order of the parts. -/
theorem Rule.reordered {F : Type u} [OrderedField F] {ds es : List Nat} {r : Nat}
    (p : Rule F ds r) (perm : ds.Perm es) :
    ∃ q : Rule F es r, ∀ x j, x.length = r → x.sum = es.sum → q.mean x j = p.mean x j := by
  have move : ∀ x i, ∃ i', Route ds x i → Route es x i' ∧ i'.Perm i := by
    intro x i
    by_cases h : Route ds x i
    · obtain ⟨i',h'⟩ := h.reorder perm
      exact ⟨i',fun _ => h'⟩
    · exact ⟨[],fun g => (h g).elim⟩
  let mv := fun x i => Classical.choose (move x i)
  have hmv := fun x i => Classical.choose_spec (move x i)
  -- Only the assignments of positive weight are carried over.
  let z := fun x => ((words r ds.length).filter fun i =>
    @decide (p.weight x i ≠ 0) (Classical.propDecidable _)).map fun i => (p.weight x i, mv x i)
  have drop : ∀ (x : List Nat) (l : List (List Nat)) (f : List Nat → F),
      sum (l.filter fun i => @decide (p.weight x i ≠ 0) (Classical.propDecidable _))
        (fun i => p.weight x i * f i) = sum l fun i => p.weight x i * f i := by
    intro x l f
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filter_cons]
      split
      · simp only [sum, ih]
      · next h =>
        have h : p.weight x i = 0 := by simpa using h
        simp only [sum, ih, h]; grind
  refine ⟨Rule.ofList z ?_ ?_ ?_, ?_⟩
  · intro x hx sx q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact p.nonneg x hx (sx.trans perm.sum_nat.symm) i
  · intro x hx sx
    have d := drop x (words r ds.length) fun _ => 1
    rw [sum.map, ← p.total x hx (sx.trans perm.sum_nat.symm)]
    refine Eq.trans (sum.congr fun _ _ => by grind) (d.trans (sum.congr fun _ _ => by grind))
  · intro x hx sx q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have ne : p.weight x i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
    exact (hmv x i (p.support x hx (sx.trans perm.sum_nat.symm) i ne)).1
  · intro x j hx sx
    unfold Rule.mean
    rw [Rule.ofList_expect _ _ _ _ hx sx, sum.map]
    refine Eq.trans (sum.congr fun i hi => ?_) (drop x (words r ds.length) fun i => (i.count j : F))
    have ne : p.weight x i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
    rw [show List.count j (mv x i) = _ from
      (hmv x i (p.support x hx (sx.trans perm.sum_nat.symm) i ne)).2.count_eq j]

/-! ## Permutations of `0, …, r-1` as lists -/

def orders (r : Nat) : List (List Nat) := (words r r).filter (·.isPerm (List.range r))

theorem mem_orders {r : Nat} {l : List Nat} : l ∈ orders r ↔ l.Perm (List.range r) := by
  simp only [orders, List.mem_filter, List.isPerm_iff, mem_words, and_iff_right_iff_imp]
  intro h
  exact ⟨by simpa using h.length_eq, fun j hj => List.mem_range.mp (h.mem_iff.mp hj)⟩

theorem nodup_orders (r : Nat) : (orders r).Nodup := (nodup_words r r).filter _

theorem orders_ne (r : Nat) : 0 < (orders r).length :=
  List.length_pos_of_mem (mem_orders.mpr (.refl (List.range r)))

section order
variable {r : Nat} {l : List Nat} (hl : l.Perm (List.range r))
include hl

private theorem ord_len : l.length = r := by simpa using hl.length_eq
private theorem ord_mem {k : Nat} : k ∈ l ↔ k < r := by rw [hl.mem_iff, List.mem_range]
private theorem ord_nodup : l.Nodup := hl.nodup_iff.mpr List.nodup_range

private theorem idx_lt {k : Nat} (hk : k < r) : l.idxOf k < r := by
  have := List.idxOf_lt_length_of_mem ((ord_mem hl).mpr hk)
  rwa [ord_len hl] at this

private theorem get_idx {k : Nat} (hk : k < r) : l[l.idxOf k]? = some k := by
  have h := List.idxOf_lt_length_of_mem ((ord_mem hl).mpr hk)
  rw [List.getElem?_eq_getElem h, List.getElem_idxOf h]

private theorem idx_get {j : Nat} (hj : j < r) : l.idxOf (l[j]?.getD 0) = j := by
  have h : j < l.length := by rwa [ord_len hl]
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  exact (ord_nodup hl).idxOf_getElem j h

/-- Recipient `j` of the relabelled vector has the amount of recipient `l[j]`. -/
theorem relabel_at (s : List Nat) {k : Nat} (hk : k < r) :
    (l.map (at' s))[l.idxOf k]?.getD 0 = s[k]?.getD 0 := by
  rw [List.getElem?_map, get_idx hl hk]; rfl

theorem relabel_perm {s : List Nat} (hs : s.length = r) : (l.map (at' s)).Perm s := by
  refine (hl.map (at' s)).trans (.of_eq ?_)
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map]
  by_cases h : k < r
  · rw [List.getElem?_range h, List.getElem?_eq_getElem (by omega)]
    simp [at', List.getElem?_eq_getElem (show k < s.length by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl

omit hl in
private theorem amount_map (f : Nat → Nat) (k j : Nat) (ds i : List Nat)
    (h : ∀ a ∈ i, f a = k ↔ a = j) : Counts.amount k ds (i.map f) = Counts.amount j ds i ∧
      (i.map f).count k = i.count j := by
  induction i generalizing ds with
  | nil => cases ds <;> simp [Counts.amount]
  | cons a i ih =>
    have ha := h a (by simp)
    constructor
    · cases ds with
      | nil => rfl
      | cons d ds =>
        have := (ih ds fun b hb => h b (by simp [hb])).1
        simp only [List.map_cons, Counts.amount, this, ha]
    · have := (ih ds fun b hb => h b (by simp [hb])).2
      simp only [List.map_cons, List.count_cons, this, beq_iff_eq, ha]

/-- An assignment for the relabelled vector, read with the original labels. -/
theorem relabel_back {ds s i : List Nat} (hs : s.length = r) (h : Route ds (l.map (at' s)) i) :
    ∃ i', Route ds s i' ∧ ∀ k, k < r → i'.count k = i.count (l.idxOf k) := by
  obtain ⟨len,lt,eq⟩ := route_iff.mp h
  rw [List.length_map, ord_len hl] at lt
  have key (k : Nat) (hk : k < r) : ∀ a ∈ i, l[a]?.getD 0 = k ↔ a = l.idxOf k := by
    intro a ha
    constructor
    · rintro rfl; exact (idx_get hl (lt a ha)).symm
    · rintro rfl; rw [get_idx hl hk]; rfl
  refine ⟨i.map fun a => l[a]?.getD 0, route_iff.mpr ⟨by simpa using len,?_,?_⟩,
    fun k hk => (amount_map _ k _ ds i (key k hk)).2⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    have h' : a < l.length := by rw [ord_len hl]; exact lt a ha
    rw [List.getElem?_eq_getElem h', Option.getD_some, hs]
    exact (ord_mem hl).mp (List.getElem_mem h')
  · intro k
    by_cases hk : k < r
    · rw [(amount_map _ k _ ds i (key k hk)).1, eq, relabel_at hl s hk]
    · rw [List.getElem?_eq_none (by omega)]
      have : ∀ a ∈ i.map (fun a => l[a]?.getD 0), a ≠ k := by
        intro b hb e
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
        have h' : a < l.length := by rw [ord_len hl]; exact lt a ha
        rw [List.getElem?_eq_getElem h', Option.getD_some] at e
        exact hk (e ▸ (ord_mem hl).mp (List.getElem_mem h'))
      generalize i.map (fun a => l[a]?.getD 0) = i' at this
      clear eq len key lt h
      induction i' generalizing ds with
      | nil => cases ds <;> rfl
      | cons b i' ih =>
        cases ds with
        | nil => rfl
        | cons d ds =>
          rw [Counts.amount, ite_eq_right (this b (by simp))]
          simpa using ih (ds := ds) fun c hc => this c (by simp [hc])

/-- The converse direction: an assignment for `s` pays the relabelled vector. -/
theorem relabel_forth {ds s i : List Nat} (hs : s.length = r) (h : Route ds s i) :
    ∃ i', Route ds (l.map (at' s)) i' ∧ ∀ j, j < r → i'.count j = i.count (l[j]?.getD 0) := by
  obtain ⟨len,lt,eq⟩ := route_iff.mp h
  rw [hs] at lt
  have key (j : Nat) (hj : j < r) : ∀ a ∈ i, l.idxOf a = j ↔ a = l[j]?.getD 0 := by
    intro a ha
    constructor
    · rintro rfl; rw [get_idx hl (lt a ha)]; rfl
    · rintro rfl; exact idx_get hl hj
  refine ⟨i.map l.idxOf, route_iff.mpr ⟨by simpa using len,?_,?_⟩,
    fun j hj => (amount_map _ j _ ds i (key j hj)).2⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    rw [List.length_map, ord_len hl]
    exact idx_lt hl (lt a ha)
  · intro j
    by_cases hj : j < r
    · rw [(amount_map _ j _ ds i (key j hj)).1, eq, List.getElem?_map,
        List.getElem?_eq_getElem (show j < l.length by rw [ord_len hl]; exact hj)]
      rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map, ord_len hl]; omega)]
      have : ∀ a ∈ i.map l.idxOf, a ≠ j := by
        intro b hb e
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
        exact hj (e ▸ idx_lt hl (lt a ha))
      generalize i.map l.idxOf = i' at this
      clear eq len key lt h
      induction i' generalizing ds with
      | nil => cases ds <;> rfl
      | cons b i' ih =>
        cases ds with
        | nil => rfl
        | cons d ds =>
          rw [Counts.amount, ite_eq_right (this b (by simp))]
          simpa using ih (ds := ds) fun c hc => this c (by simp [hc])
end order

/-- Two orderings of the same amounts differ by a relabelling. -/
theorem perm_relabel {x s : List Nat} (h : x.Perm s) :
    ∃ l : List Nat, l.Perm (List.range s.length) ∧ x = l.map (at' s) := by
  have base : s = (List.range s.length).map (at' s) := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map]
    by_cases h : k < s.length
    · simp [List.getElem?_range h, at', List.getElem?_eq_getElem h]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt h),
        List.getElem?_eq_none (show (List.range s.length).length ≤ k by simp; omega)]
  have key : ∀ (f : Nat → Nat) (a b : List Nat), a.Perm b → ∀ m, b = m.map f →
      ∃ l : List Nat, l.Perm m ∧ a = l.map f := by
    intro f a b h
    induction h with
    | nil => intro m e; exact ⟨m,.refl _,e⟩
    | cons c _ ih =>
      intro m e
      cases m with
      | nil => simp at e
      | cons k m =>
        simp only [List.map_cons, List.cons.injEq] at e
        obtain ⟨l,p,q⟩ := ih m e.2
        exact ⟨k::l,p.cons k,by simp [e.1,q]⟩
    | swap c d l =>
      intro m e
      rcases m with _ | ⟨k,_ | ⟨k',m⟩⟩ <;> simp at e
      exact ⟨k'::k::m,.swap ..,by simp [e]⟩
    | trans _ _ h₁ h₂ =>
      intro m e
      obtain ⟨l,p,q⟩ := h₂ m e
      obtain ⟨l',p',q'⟩ := h₁ l q
      exact ⟨l',p'.trans p,q'⟩
  exact key _ x s h _ base

/-! ## Averaging a rule over the relabellings -/

private def flip (a b k : Nat) : Nat := if k = a then b else if k = b then a else k

private theorem flip_flip (a b k : Nat) : flip a b (flip a b k) = k := by
  unfold flip; split <;> split <;> (try split) <;> omega

variable {F : Type u} [OrderedField F] {ds : List Nat} {r : Nat} {ε : F}

/-- The expected count at position `k` of `s`, averaged over all relabellings. -/
def Rule.average (p : Rule F ds r) (s : List Nat) (k : Nat) : F :=
  (sum (orders r) fun l => p.mean (l.map (at' s)) (l.idxOf k)) / (orders r).length

private theorem orders_flip {a b : Nat} (ha : a < r) (hb : b < r) :
    ((orders r).map (·.map (flip a b))).Perm (orders r) := by
  have inj : ∀ x y : Nat, flip a b x = flip a b y → x = y := fun x y e => by
    have := congrArg (flip a b) e
    rwa [flip_flip, flip_flip] at this
  have closed : ∀ l, l ∈ orders r → l.map (flip a b) ∈ orders r := by
    intro l h
    have h := mem_orders.mp h
    apply mem_orders.mpr
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact (ord_nodup h).imp fun ne e => ne (inj _ _ e)
    · intro k
      rw [List.mem_range, List.mem_map]
      constructor
      · rintro ⟨c,hc,rfl⟩
        have := (ord_mem h).mp hc
        unfold flip; split <;> (try split) <;> omega
      · intro hk
        refine ⟨flip a b k,(ord_mem h).mpr ?_,flip_flip ..⟩
        unfold flip; split <;> (try split) <;> omega
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_orders r)).mpr ?_
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine (nodup_orders r).imp ?_
    intro x y ne e
    apply ne
    have := congrArg (List.map (flip a b)) e
    simpa [List.map_map, Function.comp_def, flip_flip] using this
  · intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨m,hm,rfl⟩; exact closed m hm
    · intro h
      exact ⟨_,closed l h,by simp [List.map_map, Function.comp_def, flip_flip]⟩

private theorem idxOf_flip (a b k : Nat) (l : List Nat) :
    (l.map (flip a b)).idxOf (flip a b k) = l.idxOf k := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    have : (flip a b c == flip a b k) = (c == k) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro e
        have := congrArg (flip a b) e
        rwa [flip_flip, flip_flip] at this
      · rintro rfl; rfl
    rw [this]

private theorem relabel_valid {l s : List Nat} {n : Nat} (hl : l ∈ orders r) (hs : s.length = r)
    (bal : s.sum = n) : (l.map (at' s)).length = r ∧ (l.map (at' s)).sum = n := by
  have h := mem_orders.mp hl
  exact ⟨by rw [List.length_map, ord_len h], (relabel_perm h hs).sum_nat.trans bal⟩

/-- After averaging, equal amounts have expected counts within `ε`, at whatever positions
of whatever demand vectors they stand. -/
theorem Rule.average_close {p : Rule F ds r} (h : p.Variation ε) (s t : List Nat)
    (hs : s.length = r) (bs : s.sum = ds.sum) (ht : t.length = r) (bt : t.sum = ds.sum)
    (k m : Nat) (hk : k < r) (hm : m < r) (e : s[k]?.getD 0 = t[m]?.getD 0) :
    p.average s k ≤ p.average t m + ε := by
  have pn := cast_pos (F := F).mpr (orders_ne r)
  have key : (sum (orders r) fun l => p.mean (l.map (at' s)) (l.idxOf k)) ≤
      (sum (orders r) fun l => p.mean (l.map (at' t)) (l.idxOf m)) + (orders r).length * ε := by
    rw [← sum.perm (orders_flip hk hm), sum.map, ← sum.const, ← sum.add]
    apply sum.le
    intro l hl
    have hl' : l.map (flip k m) ∈ orders r :=
      (orders_flip hk hm).mem_iff.mp (List.mem_map_of_mem hl)
    have fm : flip k m k = m := by unfold flip; simp
    have fk : flip k m m = k := by have := flip_flip k m k; rwa [fm] at this
    have u := relabel_valid hl' hs bs
    have v := relabel_valid hl ht bt
    have ix : (l.map (flip k m)).idxOf k = l.idxOf m := by
      have := idxOf_flip k m m l
      rwa [fk] at this
    have a := relabel_at (mem_orders.mp hl') s hk
    rw [ix] at a ⊢
    exact h _ _ u.1 u.2 v.1 v.2 _ (idx_lt (mem_orders.mp hl) hm)
      (a.trans (e.trans (relabel_at (mem_orders.mp hl) t hm).symm))
  unfold average
  rw [div_le pn]
  have q := mul_div (a := sum (orders r) fun l => p.mean (l.map (at' t)) (l.idxOf m)) pn
  have : ((orders r).length : F) * ((sum (orders r) fun l => p.mean (l.map (at' t)) (l.idxOf m)) /
      (orders r).length + ε) = (sum (orders r) fun l => p.mean (l.map (at' t)) (l.idxOf m)) +
      (orders r).length * ε := by grind
  rwa [this]

/-- An inequality between the counts of every assignment that pays `s` holds for the averages. -/
theorem Rule.average_bound (p : Rule F ds r) (s : List Nat) (hs : s.length = r)
    (bs : s.sum = ds.sum) (w : Nat → F) (c : F)
    (h : ∀ i, Route ds s i → c ≤ sum (List.range r) fun k => w k * (i.count k : F)) :
    c ≤ sum (List.range r) fun k => w k * p.average s k := by
  have pn := cast_pos (F := F).mpr (orders_ne r)
  have key : (orders r).length * c ≤
      sum (orders r) fun l => sum (List.range r) fun k => w k * p.mean (l.map (at' s)) (l.idxOf k) := by
    rw [← sum.const]
    apply sum.le
    intro l hl
    have v := relabel_valid hl hs bs
    have low := p.expect_le v.1 v.2 (f := fun _ => c)
      (g := fun i => sum (List.range r) fun k => w k * (i.count (l.idxOf k) : F)) (by
        intro i hi
        obtain ⟨i',hi',e⟩ := relabel_back (mem_orders.mp hl) hs hi
        have := h i' hi'
        rwa [sum.congr fun k hk => by rw [e k (List.mem_range.mp hk)]] at this)
    rw [p.expect_const v.1 v.2] at low
    refine Std.le_trans low (Std.le_of_eq ?_)
    unfold mean expect
    rw [sum.congr fun i _ => (sum.mul (List.range r) (p.weight _ i) _).symm, sum.comm]
    apply sum.congr
    intro k _
    rw [← sum.mul]
    exact sum.congr fun _ _ => by grind
  apply le_of_mul pn
  refine Std.le_trans key (Std.le_of_eq ?_)
  rw [← sum.mul, sum.comm]
  apply sum.congr
  intro k _
  rw [sum.mul]
  unfold average
  have q := mul_div (a := sum (orders r) fun l => p.mean (l.map (at' s)) (l.idxOf k)) pn
  grind

end Coordination.Denominations.Minimax
