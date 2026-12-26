import PanZk.Zkvm.KeyWeight
import PanZk.Zkvm.LineFold

/-! # The line degree of one key's weight and correction

`KeyWeight.Key.weight` and `Key.correction` at `BinExt320`, with every
query coordinate an affine map of the line variable, are polynomials of
bounded degree along every line (`LineFold.Bounded`). The bound is the
row of `docs/notes/cycle-degree.md`'s table of the contribution it comes
from, and the largest row is at most 79 inside the registration envelope.

The kernels are counted on lists of maps each with its own degree bound
(`Co`): a coordinate has degree one, a padding zero degree zero. A kernel
reading a list costs the sum of its entries' degrees, a pairing of two
lists (`eqPair`) one per pair.
-/

namespace PanZk.Zkvm.KeyWeightDegree

open PanZk.Zkvm.LineFold PanZk.Zkvm.KeyWeight Dsig.Sheetpan

set_option autoImplicit false

variable {ι : Type}

/-- A map of the point with a bound on its degree along lines. -/
abbrev Co (ι : Type) := ((ι → E) → E) × Nat

def Good (ps : List (Co ι)) : Prop := ∀ p ∈ ps, Bounded p.2 p.1

/-- The values of a list of maps at `x`. -/
def vals (ps : List (Co ι)) (x : ι → E) : List E := ps.map fun p => p.1 x

def dsum (ps : List (Co ι)) : Nat := (ps.map Prod.snd).sum

/-- A padding zero. -/
def zeroCo : Co ι := (fun _ => 0, 0)

/-- The common prefix of two lists, one degree per pair. -/
def dpair : List (Co ι) → List (Co ι) → Nat
  | p :: ps, q :: qs => max p.2 q.2 + dpair ps qs
  | _, _ => 0

@[simp] theorem vals_length (ps : List (Co ι)) (x : ι → E) : (vals ps x).length = ps.length := by
  simp [vals]

@[simp] theorem vals_nil (x : ι → E) : vals ([] : List (Co ι)) x = [] := rfl
@[simp] theorem vals_cons (p : Co ι) (ps : List (Co ι)) (x : ι → E) :
    vals (p :: ps) x = p.1 x :: vals ps x := rfl

@[simp] theorem dsum_nil : dsum ([] : List (Co ι)) = 0 := rfl
@[simp] theorem dsum_cons (p : Co ι) (ps : List (Co ι)) : dsum (p :: ps) = p.2 + dsum ps := by
  simp [dsum]

theorem Good.cons {p : Co ι} {ps : List (Co ι)} (h : Good (p :: ps)) : Bounded p.2 p.1 ∧ Good ps :=
  ⟨h p (List.mem_cons_self ..), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem Good.take {ps : List (Co ι)} (h : Good ps) (n : Nat) : Good (ps.take n) :=
  fun p hp => h p (List.mem_of_mem_take hp)

theorem Good.drop {ps : List (Co ι)} (h : Good ps) (n : Nat) : Good (ps.drop n) :=
  fun p hp => h p (List.mem_of_mem_drop hp)

theorem vals_take (ps : List (Co ι)) (n : Nat) (x : ι → E) : vals (ps.take n) x = (vals ps x).take n := by
  simp [vals, List.map_take]

theorem vals_drop (ps : List (Co ι)) (n : Nat) (x : ι → E) : vals (ps.drop n) x = (vals ps x).drop n := by
  simp [vals, List.map_drop]

theorem dsum_take_drop (ps : List (Co ι)) (n : Nat) : dsum (ps.take n) + dsum (ps.drop n) = dsum ps := by
  simp only [dsum, ← List.sum_append, ← List.map_append, List.take_append_drop]

theorem dsum_le_length {ps : List (Co ι)} (h : ∀ p ∈ ps, p.2 ≤ 1) : dsum ps ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [dsum_cons, List.length_cons]
    have := h p (List.mem_cons_self ..)
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    omega

/-! ## Rules -/

theorem _root_.PanZk.Zkvm.LineFold.Bounded.le {d n : Nat} {f : (ι → E) → E} (h : Bounded d f) (le : d ≤ n) : Bounded n f := by
  intro x y
  obtain ⟨p, hp, hv⟩ := h x y
  exact ⟨p, Nat.le_trans hp (Nat.succ_le_succ le), hv⟩

theorem zero_bounded (d : Nat) : Bounded (ι := ι) d (fun _ => 0) := (const 0).le (Nat.zero_le _)
theorem one_bounded (d : Nat) : Bounded (ι := ι) d (fun _ => 1) := (const 1).le (Nat.zero_le _)
theorem const_bounded (d : Nat) (a : E) : Bounded (ι := ι) d (fun _ => a) := (const a).le (Nat.zero_le _)

theorem _root_.PanZk.Zkvm.LineFold.Bounded.add {d : Nat} {f g : (ι → E) → E} (hf : Bounded d f) (hg : Bounded d g) :
    Bounded d (fun x => f x + g x) := by
  have h := hf.plus hg
  rwa [Nat.max_self] at h

theorem _root_.PanZk.Zkvm.LineFold.Bounded.mul {a b d : Nat} {f g : (ι → E) → E} (hf : Bounded a f) (hg : Bounded b g)
    (le : a + b ≤ d) : Bounded d (fun x => f x * g x) :=
  (hf.times hg).le le

theorem _root_.PanZk.Zkvm.LineFold.Bounded.ite (c : Prop) [Decidable c] {d : Nat} {f g : (ι → E) → E}
    (hf : c → Bounded d f) (hg : ¬ c → Bounded d g) : Bounded d (fun x => if c then f x else g x) := by
  by_cases h : c
  · simpa [h] using hf h
  · simpa [h] using hg h

theorem sumMap_bounded {α : Type} {d : Nat} (xs : List α) (f : α → (ι → E) → E)
    (h : ∀ a ∈ xs, Bounded d (f a)) : Bounded d (fun x => sumMap xs fun a => f a x) := by
  induction xs with
  | nil => exact zero_bounded d
  | cons a xs ih =>
    exact (h a (List.mem_cons_self ..)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem prodMap_bounded {α : Type} (xs : List α) (f : α → (ι → E) → E) (d : α → Nat)
    (h : ∀ a ∈ xs, Bounded (d a) (f a)) :
    Bounded (xs.map d).sum (fun x => prodMap xs fun a => f a x) := by
  induction xs with
  | nil => exact one_bounded 0
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).times (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-! ## Equality kernels -/

theorem eqBit_bounded {d : Nat} {f : (ι → E) → E} (h : Bounded d f) (b : Bool) :
    Bounded d (fun x => eqBit (f x) b) := by
  cases b
  · exact (one_bounded d).add h
  · exact h

theorem eqIdx_bounded (ps : List (Co ι)) (h : Good ps) (i : Nat) :
    Bounded (dsum ps) (fun x => eqIdx (vals ps x) i) := by
  induction ps generalizing i with
  | nil => exact one_bounded 0
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := h.cons
    exact (eqBit_bounded hp _).times (ih hps _)

theorem eqPair_bounded (ps qs : List (Co ι)) (hp : Good ps) (hq : Good qs) :
    Bounded (dpair ps qs) (fun x => eqPair (vals ps x) (vals qs x)) := by
  induction ps generalizing qs with
  | nil => exact one_bounded 0
  | cons p ps ih =>
    cases qs with
    | nil => exact one_bounded 0
    | cons q qs =>
      obtain ⟨h1, h2⟩ := hp.cons
      obtain ⟨h3, h4⟩ := hq.cons
      have a : Bounded (max p.2 q.2) (fun x => 1 + p.1 x + q.1 x) :=
        ((one_bounded _).add (h1.le (Nat.le_max_left _ _))).add (h3.le (Nat.le_max_right _ _))
      exact a.times (ih qs h2 h4)

theorem dpair_le (ps qs : List (Co ι)) : dpair ps qs ≤ dsum ps + dsum qs := by
  induction ps generalizing qs with
  | nil => simp [dpair]
  | cons p ps ih =>
    cases qs with
    | nil => simp [dpair]
    | cons q qs => simp only [dpair, dsum_cons]; have := ih qs; omega

theorem dpair_le_length (ps qs : List (Co ι)) (h : ∀ p ∈ ps, p.2 ≤ 1) (h' : ∀ q ∈ qs, q.2 ≤ 1) :
    dpair ps qs ≤ min ps.length qs.length := by
  induction ps generalizing qs with
  | nil => simp [dpair]
  | cons p ps ih =>
    cases qs with
    | nil => simp [dpair]
    | cons q qs =>
      simp only [dpair, List.length_cons]
      have := h p (List.mem_cons_self ..)
      have := h' q (List.mem_cons_self ..)
      have := ih qs (fun a ha => h a (List.mem_cons_of_mem _ ha)) (fun a ha => h' a (List.mem_cons_of_mem _ ha))
      omega

/-! ## The carry recurrences -/

/-- Every state of a vector has degree at most `d`. -/
def States (d : Nat) (dp : (ι → E) → List E) : Prop := ∀ s, Bounded d (fun x => at8 (dp x) s)

theorem at8_range (n : Nat) (f : Nat → E) (t : Nat) :
    at8 ((List.range n).map f) t = if t < n then f t else 0 := by
  unfold at8
  by_cases h : t < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

theorem states_const (n : Nat) (f : Nat → E) (d : Nat) :
    States (ι := ι) d (fun _ => (List.range n).map f) := by
  intro s
  simp only [at8_range]
  exact const_bounded d _

theorem shiftedStep_states {d e : Nat} {dp : (ι → E) → List E} (h : States d dp)
    (p : (ι → E) → Bool → Bool → E) (hp : ∀ xb yb, Bounded e (fun x => p x xb yb))
    (dbit lo hi full : Bool) :
    States (d + e) (fun x => shiftedStep (dp x) (p x) dbit lo hi full) := by
  intro t
  simp only [shiftedStep, at8_range]
  refine Bounded.ite _ (fun _ => ?_) (fun _ => zero_bounded _)
  refine sumMap_bounded _ _ fun s _ => sumMap_bounded _ _ fun xb _ => ?_
  exact Bounded.ite _ (fun _ => (h s).times (hp _ _)) (fun _ => zero_bounded _)

theorem shiftedRun_states (delta lo hi : Nat) (full : Bool) :
    ∀ (rs hs : List (Co ι)) (u d : Nat) (dp : (ι → E) → List E), Good rs → Good hs → States d dp →
      States (d + dsum rs + dsum hs)
        (fun x => shiftedRun delta lo hi full u (vals rs x) (vals hs x) (dp x))
  | [], hs, u, d, dp, _, _, h => by
    intro s
    have : ∀ x, shiftedRun delta lo hi full u (vals ([] : List (Co ι)) x) (vals hs x) (dp x) = dp x := by
      intro x; simp [shiftedRun]
    simp only [this]
    exact (h s).le (by omega)
  | r :: rs, [], u, d, dp, _, _, h => by
    intro s
    have : ∀ x, shiftedRun delta lo hi full u (vals (r :: rs) x) (vals ([] : List (Co ι)) x) (dp x) = dp x := by
      intro x; simp [shiftedRun]
    simp only [this]
    exact (h s).le (by omega)
  | r :: rs, q :: hs, u, d, dp, hr, hh, h => by
    obtain ⟨hr1, hr2⟩ := hr.cons
    obtain ⟨hh1, hh2⟩ := hh.cons
    have step := shiftedStep_states h (fun x xb yb => eqBit (r.1 x) xb * eqBit (q.1 x) yb)
      (fun xb yb => (eqBit_bounded hr1 xb).times (eqBit_bounded hh1 yb))
      (delta.testBit u) (lo.testBit u) (full || hi.testBit u) full
    have ih := shiftedRun_states delta lo hi full rs hs (u + 1) _ _ hr2 hh2 step
    intro s
    exact (ih s).le (by simp only [dsum_cons]; omega)

theorem shifted_bounded (rs hs : List (Co ι)) (hr : Good rs) (hh : Good hs) (a b n : Nat) :
    Bounded (dsum rs + dsum hs) (fun x => shifted (vals rs x) (vals hs x) a b n) := by
  simp only [shifted, vals_length]
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  refine Bounded.ite _ (fun _ => one_bounded _) fun _ => ?_
  refine Bounded.ite _ (fun _ => (eqPair_bounded rs hs hr hh).le (dpair_le rs hs)) fun _ => ?_
  have h := shiftedRun_states ((b + 2 ^ rs.length - a % 2 ^ rs.length) % 2 ^ rs.length) a (a + n)
    (a + n == 2 ^ rs.length) rs hs 0 0 _ hr hh
    (states_const 8 (fun s => if s == 2 + (a + n == 2 ^ rs.length).toNat then (1 : E) else 0) 0)
  rw [Nat.zero_add] at h
  exact (h 3).add (h 7)

theorem rangeStep_states {d e : Nat} {dp : (ι → E) → List E} (h : States d dp)
    {r : (ι → E) → E} (hr : Bounded e r) (lo hi full : Bool) :
    States (d + e) (fun x => rangeStep (dp x) (r x) lo hi full) := by
  intro t
  simp only [rangeStep, at8_range]
  refine Bounded.ite _ (fun _ => ?_) (fun _ => zero_bounded _)
  refine sumMap_bounded _ _ fun s _ => sumMap_bounded _ _ fun xb _ => ?_
  exact Bounded.ite _ (fun _ => (h s).times (eqBit_bounded hr _)) (fun _ => zero_bounded _)

theorem rangeRun_states (lo hi : Nat) (full : Bool) :
    ∀ (rs : List (Co ι)) (u d : Nat) (dp : (ι → E) → List E), Good rs → States d dp →
      States (d + dsum rs) (fun x => rangeRun lo hi full u (vals rs x) (dp x))
  | [], u, d, dp, _, h => by
    intro s
    have : ∀ x, rangeRun lo hi full u (vals ([] : List (Co ι)) x) (dp x) = dp x := by
      intro x; simp [rangeRun]
    simp only [this]
    exact (h s).le (by simp)
  | r :: rs, u, d, dp, hr, h => by
    obtain ⟨hr1, hr2⟩ := hr.cons
    have step := rangeStep_states h hr1 (lo.testBit u) (full || hi.testBit u) full
    have ih := rangeRun_states lo hi full rs (u + 1) _ _ hr2 step
    intro s
    exact (ih s).le (by simp only [dsum_cons]; omega)

theorem rangeSum_bounded (rs : List (Co ι)) (hr : Good rs) (a n : Nat) :
    Bounded (dsum rs) (fun x => rangeSum (vals rs x) a n) := by
  simp only [rangeSum, vals_length]
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  refine Bounded.ite _ (fun _ => one_bounded _) fun _ => ?_
  have h := rangeRun_states a (a + n) (a + n == 2 ^ rs.length) rs 0 0 _ hr
    (states_const 4 (fun s => if s == 2 + (a + n == 2 ^ rs.length).toNat then (1 : E) else 0) 0)
  rw [Nat.zero_add] at h
  exact h 3

/-! ## Entries, padding and slices -/

theorem getD_vals (ps : List (Co ι)) (k : Nat) (x : ι → E) :
    (vals ps x).getD k 0 = (ps.getD k zeroCo).1 x := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [vals] using ih k

theorem getD_good {ps : List (Co ι)} (h : Good ps) (k : Nat) :
    Bounded (ps.getD k zeroCo).2 (ps.getD k zeroCo).1 := by
  induction ps generalizing k with
  | nil => exact zero_bounded 0
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := h.cons
    cases k with
    | zero => exact h1
    | succ k => simpa using ih h2 k

theorem getD_bounded {ps : List (Co ι)} (h : Good ps) (k : Nat) :
    Bounded (ps.getD k zeroCo).2 (fun x => (vals ps x).getD k 0) := by
  simp only [getD_vals]; exact getD_good h k

theorem dsum_split (ps : List (Co ι)) (k : Nat) :
    dsum (ps.take k) + (ps.getD k zeroCo).2 + dsum (ps.drop (k + 1)) = dsum ps := by
  induction ps generalizing k with
  | nil => simp [zeroCo]
  | cons p ps ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih k
      simp only [List.take_succ_cons, List.drop_succ_cons, dsum_cons, List.getD_cons_succ]
      omega

theorem dsum_last (ps : List (Co ι)) :
    (ps.getD (ps.length - 1) zeroCo).2 + dsum (ps.take (ps.length - 1)) = dsum ps := by
  have h := dsum_split ps (ps.length - 1)
  have : ps.drop (ps.length - 1 + 1) = [] := by
    apply List.drop_of_length_le; omega
  rw [this] at h; simp only [dsum_nil] at h; omega

theorem dsum_first (ps : List (Co ι)) : (ps.getD 0 zeroCo).2 + dsum (ps.drop 1) = dsum ps := by
  cases ps with
  | nil => simp [zeroCo]
  | cons p ps => simp

def padCo (n : Nat) (ps : List (Co ι)) : List (Co ι) := ps ++ List.replicate (n - ps.length) zeroCo

theorem padTo_vals (n : Nat) (ps : List (Co ι)) (x : ι → E) :
    padTo n (vals ps x) = vals (padCo n ps) x := by
  simp [padTo, padCo, vals, List.map_replicate, zeroCo]

theorem padCo_good {ps : List (Co ι)} (h : Good ps) (n : Nat) : Good (padCo n ps) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · rw [List.eq_of_mem_replicate hp]; exact zero_bounded 0

theorem sum_replicate_zero (k : Nat) : (List.replicate k (0 : Nat)).sum = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem dsum_padCo (n : Nat) (ps : List (Co ι)) : dsum (padCo n ps) = dsum ps := by
  simp only [padCo, dsum, List.map_append, List.sum_append, List.map_replicate, zeroCo,
    sum_replicate_zero, Nat.add_zero]

theorem padCo_length (n : Nat) (ps : List (Co ι)) : (padCo n ps).length = max n ps.length := by
  simp [padCo]; omega

/-! ## Lane weights -/

theorem child_bounded (rs hs : List (Co ι)) (hr : Good rs) (hh : Good hs) (a b n : Nat) :
    Bounded (dsum rs + dsum hs) (fun x => child (vals rs x) (vals hs x) a b n) := by
  simp only [child, vals_length, getD_vals, ← vals_take, ← vals_drop]
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  have top := getD_good hr (rs.length - 1)
  have r0 := eqBit_bounded (getD_good hh 0) (b % 2 == 1)
  have sh (a' b' n' : Nat) := shifted_bounded _ _ (hr.take (rs.length - 1)) (hh.drop 1) a' b' n'
  have e1 := dsum_last rs
  have e2 := dsum_first hs
  refine Bounded.add ?_ ?_
  · refine Bounded.ite _ (fun _ => ?_) (fun _ => zero_bounded _)
    exact ((((one_bounded _).add top).times r0).times (sh _ _ _)).le (by omega)
  · refine Bounded.ite _ (fun _ => ?_) (fun _ => zero_bounded _)
    exact ((top.times r0).times (sh _ _ _)).le (by omega)

theorem stride4_bounded (rs hs : List (Co ι)) (hr : Good rs) (hh : Good hs) (a b n : Nat) :
    Bounded (dsum rs + dsum hs) (fun x => stride4 (vals rs x) (vals hs x) a b n) := by
  simp only [stride4, vals_length, ← vals_take, ← vals_drop]
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  refine sumMap_bounded _ _ fun q _ => ?_
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  have e1 := dsum_take_drop rs (rs.length - 2)
  have e2 := dsum_take_drop hs 2
  exact (((eqIdx_bounded _ (hr.drop _) q).times (eqIdx_bounded _ (hh.take 2) _)).times
    (shifted_bounded _ _ (hr.take _) (hh.drop 2) _ _ _)).le (by omega)

theorem laneWeight_bounded (lane : LaneRef) (rs hs : List (Co ι)) (hr : Good rs) (hh : Good hs)
    (start n : Nat) :
    Bounded (dsum rs + dsum hs) (fun x => laneWeight lane (vals rs x) (vals hs x) start n) := by
  cases lane with
  | same => exact shifted_bounded rs hs hr hh _ _ _
  | shift d => exact shifted_bounded rs hs hr hh _ _ _
  | child off => exact child_bounded rs hs hr hh _ _ _
  | stride4 off => exact stride4_bounded rs hs hr hh _ _ _
  | fixed fl => exact (rangeSum_bounded rs hr _ _).times (eqIdx_bounded hs hh fl)

/-! ## Basis weights, scales and monomials -/

theorem tildeRun_bounded (c : Consts E) (f : Nat) :
    ∀ (u : Nat) (ps : List (Co ι)), Good ps →
      Bounded (dsum ps) (fun x => tildeRun c f u (vals ps x))
  | _, [], _ => one_bounded 0
  | u, p :: ps, h => by
    obtain ⟨h1, h2⟩ := h.cons
    have a : Bounded p.2 (fun x => 1 + p.1 x + p.1 x * c.xFrob ((f + u) % 64)) :=
      ((one_bounded _).add h1).add ((h1.times (const_bounded 0 _)).le (by omega))
    exact a.times (tildeRun_bounded c f (u + 1) ps h2)

theorem tildeGf_bounded (c : Consts E) (f : Nat) (ps : List (Co ι)) (h : Good ps) :
    Bounded (dsum (ps.take 6)) (fun x => tildeGf c f (vals ps x)) := by
  simp only [tildeGf, ← vals_take]
  exact tildeRun_bounded c _ 0 _ (h.take 6)

theorem tildeBeta_bounded (c : Consts E) (f : Nat) (ps : List (Co ι)) (h : Good ps) :
    Bounded (dsum ((ps.drop 6).take 3) + dsum (ps.take 6)) (fun x => tildeBeta c f (vals ps x)) := by
  simp only [tildeBeta, ← vals_take, ← vals_drop]
  have k := eqIdx_bounded _ ((h.drop 6).take 3)
  refine Bounded.times ?_ (tildeRun_bounded c _ 0 _ (h.take 6))
  exact (k 0).add (sumMap_bounded _ _ fun i _ => ((k i).times (const_bounded 0 _)).le (by omega))

/-- The degree of the scale of index `j`. -/
def scaleDeg (ps : List (Co ι)) (j : Nat) : Nat :=
  ((List.range 8).map fun b => if j.testBit b then (ps.getD b zeroCo).2 else 0).sum

theorem scale_bounded (ps : List (Co ι)) (h : Good ps) (j : Nat) :
    Bounded (scaleDeg ps j) (fun x => scale (vals ps x) j) := by
  unfold scale scaleDeg
  refine prodMap_bounded _ _ _ fun b _ => ?_
  cases hb : j.testBit b
  · simpa [hb] using (one_bounded (ι := ι) 0)
  · simpa [hb] using getD_bounded h b

/-- The degree of the monomial of stream offset `i`. -/
def monoDeg (ps : List (Co ι)) (w i : Nat) : Nat :=
  ((List.range w).map fun b => if i.testBit b then (ps.getD b zeroCo).2 else 0).sum

theorem mono_bounded (ps : List (Co ι)) (h : Good ps) (w i : Nat) :
    Bounded (monoDeg ps w i) (fun x => mono (vals ps x) w i) := by
  unfold mono monoDeg
  refine prodMap_bounded _ _ _ fun b _ => ?_
  cases hb : i.testBit b
  · simpa [hb] using (one_bounded (ι := ι) 0)
  · simpa [hb] using getD_bounded h b

theorem segSel_bounded (L : Layout) (seg : Nat) (ps : List (Co ι)) (h : Good ps) :
    Bounded (dsum (ps.drop (L.seg seg).vars)) (fun x => segSel L seg (vals ps x)) := by
  simp only [segSel, ← vals_drop]; exact eqIdx_bounded _ (h.drop _) _

theorem shiftBilinear_bounded (op : Nat) (rs hs : List (Co ι)) (hr : Good rs) (hh : Good hs) :
    Bounded (dsum rs + dsum hs) (fun x => shiftBilinear op (vals rs x) (vals hs x)) := by
  unfold shiftBilinear
  refine sumMap_bounded _ _ fun dst _ => ?_
  cases srcBit op dst with
  | none => exact zero_bounded _
  | some src => exact (eqIdx_bounded rs hr dst).times (eqIdx_bounded hs hh src)

theorem constBits_bounded (w : Nat) (rs : List (Co ι)) (hr : Good rs) :
    Bounded (dsum rs) (fun x => constBits w (vals rs x)) := by
  unfold constBits
  exact sumMap_bounded _ _ fun j _ => Bounded.ite _ (fun _ => eqIdx_bounded rs hr j) (fun _ => zero_bounded _)

theorem dsum_three (ps : List (Co ι)) (a b : Nat) :
    dsum (ps.take a) + dsum ((ps.drop a).take b) + dsum (ps.drop (a + b)) = dsum ps := by
  have h1 := dsum_take_drop ps a
  have h2 := dsum_take_drop (ps.drop a) b
  rw [List.drop_drop] at h2
  omega

/-! ## Word regions -/

theorem wordSide_bounded (lin : WLin) (start count : Nat) (rJ rLane rhoJ rhoW rhoLane : List (Co ι))
    (h1 : Good rJ) (h2 : Good rLane) (h3 : Good rhoJ) (h4 : Good rhoW) (h5 : Good rhoLane) :
    Bounded (dsum rLane + dsum rhoLane + dsum rhoW + (dsum rJ + dsum rhoJ))
      (fun x => wordSide lin start count (vals rJ x) (vals rLane x) (vals rhoJ x) (vals rhoW x)
        (vals rhoLane x)) := by
  unfold wordSide
  refine sumMap_bounded _ _ fun t _ => ?_
  exact ((laneWeight_bounded t.lane rLane rhoLane h2 h5 _ _).times (eqIdx_bounded rhoW h4 _)).times
    (shiftBilinear_bounded t.op rJ rhoJ h1 h3)

/-- `A + γ (B + γ C)` with each side of degree at most `S`. -/
theorem sides_bounded {S : Nat} (g : Co ι) (hg : Bounded g.2 g.1) {a b c : (ι → E) → E}
    (ha : Bounded S a) (hb : Bounded S b) (hc : Bounded S c) :
    Bounded (2 * g.2 + S) (fun x => a x + g.1 x * (b x + g.1 x * c x)) := by
  refine (ha.le (by omega)).add ?_
  refine hg.mul ((hb.le (Nat.le_add_left _ g.2)).add (hg.times hc)) (by omega)

theorem wordWeight_bounded (reg : WRegion) (rJ rI rLane rho : List (Co ι)) (g : Co ι)
    (h1 : Good rJ) (h2 : Good rI) (h3 : Good rLane) (h4 : Good rho) (hg : Bounded g.2 g.1) :
    Bounded (dsum rI + 2 * g.2 + dsum rLane + dsum rJ + dsum rho)
      (fun x => wordWeight reg (vals rJ x) (vals rI x) (vals rLane x) (vals rho x) (g.1 x)) := by
  simp only [wordWeight, ← vals_take, ← vals_drop]
  have e := dsum_three rho 6 reg.wordVars
  refine sumMap_bounded _ _ fun ⟨row, i⟩ _ => ?_
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  have side (lin : WLin) := wordSide_bounded lin row.start row.count rJ rLane (rho.take 6)
    ((rho.drop 6).take reg.wordVars) (rho.drop (6 + reg.wordVars)) h1 h3 (h4.take 6)
    ((h4.drop 6).take _) (h4.drop _)
  exact (eqIdx_bounded rI h2 i).mul (sides_bounded g hg (side row.a) (side row.b) (side row.c))
    (by omega)

theorem wordConst_bounded (reg : WRegion) (rJ rI rLane : List (Co ι)) (g : Co ι)
    (h1 : Good rJ) (h2 : Good rI) (h3 : Good rLane) (hg : Bounded g.2 g.1) :
    Bounded (dsum rI + dsum rLane + 2 * g.2 + dsum rJ)
      (fun x => wordConst reg (vals rJ x) (vals rI x) (vals rLane x) (g.1 x)) := by
  unfold wordConst
  refine sumMap_bounded _ _ fun ⟨row, i⟩ _ => ?_
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  have k (w : Nat) := constBits_bounded w rJ h1
  exact ((eqIdx_bounded rI h2 i).times (rangeSum_bounded rLane h3 _ _)).mul
    (sides_bounded g hg (k _) (k _) (k _)) (by omega)

theorem wordCross_bounded (L : Layout) (reg : WRegion) (rJ rI rLane rho : List (Co ι)) (g : Co ι)
    (h1 : Good rJ) (h2 : Good rI) (h3 : Good rLane) (h4 : Good rho) (hg : Bounded g.2 g.1)
    (hseg : ∀ row ∈ reg.rows, ∀ bc, row.cross = some bc →
      (L.seg bc.seg).vars = 6 + bc.wordVars + bc.laneVars) :
    Bounded (g.2 + dsum rI + dsum rJ + dsum rLane + dsum rho)
      (fun x => wordCross L reg (vals rJ x) (vals rI x) (vals rLane x) (vals rho x) (g.1 x)) := by
  unfold wordCross
  refine sumMap_bounded _ _ fun ⟨row, i⟩ hmem => ?_
  have hrow : row ∈ reg.rows := List.fst_mem_of_mem_zipIdx hmem
  dsimp only
  cases hc : row.cross with
  | none => exact zero_bounded _
  | some bc =>
    refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
    simp only [← vals_take, ← vals_drop, vals_length, padTo_vals]
    have hv := hseg row hrow bc hc
    have e := dsum_three rho 6 bc.wordVars
    have e2 := dsum_take_drop (rho.drop (6 + bc.wordVars)) bc.laneVars
    have e3 := dsum_take_drop rho (L.seg bc.seg).vars
    have e4 : dsum (rho.take (6 + bc.wordVars + bc.laneVars)) =
        dsum (rho.take 6) + dsum ((rho.drop 6).take bc.wordVars) +
          dsum ((rho.drop (6 + bc.wordVars)).take bc.laneVars) := by
      have := dsum_three (rho.take (6 + bc.wordVars + bc.laneVars)) 6 bc.wordVars
      simp only [List.take_take, List.drop_take] at this
      rw [← this]
      congr 2 <;> simp [Nat.min_def] <;> split <;> omega
    have sh := shifted_bounded _ _
      (padCo_good h3 (max rLane.length ((rho.drop (6 + bc.wordVars)).take bc.laneVars).length))
      (padCo_good ((h4.drop (6 + bc.wordVars)).take bc.laneVars)
        (max rLane.length ((rho.drop (6 + bc.wordVars)).take bc.laneVars).length))
      row.start bc.laneBase row.count
    rw [dsum_padCo, dsum_padCo] at sh
    rw [hv] at e3
    have e5 := segSel_bounded L bc.seg rho h4
    rw [hv] at e5
    exact (((((hg.times (eqIdx_bounded rI h2 i)).times e5).times
      (shiftBilinear_bounded bc.op rJ _ h1 (h4.take 6))).times
      (eqIdx_bounded _ ((h4.drop 6).take _) bc.word)).times sh).le (by omega)

/-! ## Extension regions -/

/-- The degree of the basis weight at `rho_bit`. -/
def basisDeg (rhoBit : List (Co ι)) : Nat := dsum ((rhoBit.drop 6).take 3) + dsum (rhoBit.take 6)

theorem termBasis_bounded (c : Consts E) (t : Term) (rhoBit : List (Co ι)) (h : Good rhoBit) :
    Bounded (basisDeg rhoBit) (fun x => termBasis c t (vals rhoBit x)) := by
  unfold termBasis basisDeg
  cases t.gf with
  | none => exact tildeBeta_bounded c _ rhoBit h
  | some w =>
    simp only [← vals_take, ← vals_drop]
    exact (eqIdx_bounded _ ((h.drop 6).take 3) w).times (tildeGf_bounded c _ rhoBit h)

theorem extSide_bounded (c : Consts E) (lin : Lin) (start count : Nat)
    (rLane rhoBit rhoSlot rhoLane : List (Co ι))
    (h1 : Good rLane) (h2 : Good rhoBit) (h3 : Good rhoSlot) (h4 : Good rhoLane) :
    Bounded (dsum rLane + dsum rhoLane + dsum rhoSlot + basisDeg rhoBit)
      (fun x => extSide c lin start count (vals rLane x) (vals rhoBit x) (vals rhoSlot x)
        (vals rhoLane x)) := by
  unfold extSide
  refine sumMap_bounded _ _ fun t _ => ?_
  exact ((laneWeight_bounded t.lane rLane rhoLane h1 h4 _ _).times (eqIdx_bounded rhoSlot h3 _)).times
    (termBasis_bounded c t rhoBit h2)

theorem basisDeg_take (rho : List (Co ι)) : basisDeg (rho.take 9) = dsum (rho.take 9) := by
  have h := dsum_three (rho.take 9) 6 3
  have : (rho.take 9).drop (6 + 3) = [] := by simp
  rw [this, dsum_nil, Nat.add_zero] at h
  unfold basisDeg; omega

/-- The rows of an extension region. -/
def extRowsDeg (rI rLane rho : List (Co ι)) (g : Nat) : Nat := dsum rI + 2 * g + dsum rLane + dsum rho

/-- The zero tail of an extension region. -/
def extTailDeg (slotVars : Nat) (tBit tSlot tLane rho : List (Co ι)) (g : Nat) : Nat :=
  3 * g + (dsum tSlot + dsum ((rho.drop 9).take slotVars)) + (dsum tLane + dsum (rho.drop (9 + slotVars))) +
    dpair (tBit.take 6) ((rho.take 9).take 6) + dsum ((tBit.drop 6).take 3) + dsum (((rho.take 9).drop 6).take 3)

theorem extWeight_bounded (c : Consts E) (reg : Region) (rI rLane tBit tSlot tLane rho : List (Co ι))
    (g : Co ι) (h1 : Good rI) (h2 : Good rLane) (h3 : Good tBit) (h4 : Good tSlot) (h5 : Good tLane)
    (h6 : Good rho) (hg : Bounded g.2 g.1) :
    Bounded (max (extRowsDeg rI rLane rho g.2) (extTailDeg reg.slotVars tBit tSlot tLane rho g.2))
      (fun x => extWeight c reg (vals rI x) (vals rLane x) (vals tBit x) (vals tSlot x) (vals tLane x)
        (vals rho x) (g.1 x)) := by
  simp only [extWeight, ← vals_take, ← vals_drop]
  refine Bounded.plus ?_ ?_
  · have e := dsum_three rho 9 reg.slotVars
    have e2 := basisDeg_take rho
    refine sumMap_bounded _ _ fun ⟨row, i⟩ _ => ?_
    refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
    have side (lin : Lin) := extSide_bounded c lin row.start row.count rLane (rho.take 9)
      ((rho.drop 9).take reg.slotVars) (rho.drop (9 + reg.slotVars)) h2 (h6.take 9)
      ((h6.drop 9).take _) (h6.drop _)
    exact (eqIdx_bounded rI h1 i).mul (sides_bounded g hg (side row.a) (side row.b) (side row.c))
      (by unfold extRowsDeg; omega)
  · have slots := (eqPair_bounded tSlot _ h4 ((h6.drop 9).take reg.slotVars)).le (dpair_le _ _)
    have packed := sumMap_bounded (ι := ι) (d := dsum tSlot + dsum ((rho.drop 9).take reg.slotVars))
      reg.packedSlots (fun s x => eqIdx (vals tSlot x) s * eqIdx (vals ((rho.drop 9).take reg.slotVars) x) s)
      fun s _ => (eqIdx_bounded _ h4 s).times (eqIdx_bounded _ ((h6.drop 9).take _) s)
    have lanes : Bounded (dsum tLane + dsum (rho.drop (9 + reg.slotVars))) (fun x =>
        if reg.tail.1 = 0 ∧ reg.tail.2 - reg.tail.1 = 2 ^ reg.laneVars then
          eqPair (vals tLane x) (vals (rho.drop (9 + reg.slotVars)) x)
        else shifted (vals tLane x) (vals (rho.drop (9 + reg.slotVars)) x) reg.tail.1 reg.tail.1
          (reg.tail.2 - reg.tail.1)) :=
      Bounded.ite _ (fun _ => (eqPair_bounded _ _ h5 (h6.drop _)).le (dpair_le _ _))
        (fun _ => shifted_bounded _ _ h5 (h6.drop _) _ _ _)
    have low := eqPair_bounded _ _ (h3.take 6) ((h6.take 9).take 6)
    have high := sumMap_bounded (ι := ι) (d := dsum ((tBit.drop 6).take 3) + dsum (((rho.take 9).drop 6).take 3))
      [5, 6, 7] (fun k x => eqIdx (vals ((tBit.drop 6).take 3) x) k * eqIdx (vals (((rho.take 9).drop 6).take 3) x) k)
      fun k _ => (eqIdx_bounded _ ((h3.drop 6).take 3) k).times (eqIdx_bounded _ (((h6.take 9).drop 6).take 3) k)
    have g3 := (hg.times hg).times hg
    exact (((((g3.times (slots.add packed)).times lanes).times low).times high)).le
      (by unfold extTailDeg; omega)

theorem extConst_bounded (c : Consts E) (reg : Region) (rI rLane : List (Co ι)) (g : Co ι)
    (h1 : Good rI) (h2 : Good rLane) (hg : Bounded g.2 g.1) :
    Bounded (dsum rI + dsum rLane + 2 * g.2)
      (fun x => extConst c reg (vals rI x) (vals rLane x) (g.1 x)) := by
  unfold extConst
  refine sumMap_bounded _ _ fun ⟨row, i⟩ _ => ?_
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  have k (l : Limbs) := const_bounded (ι := ι) 0 (c.ext l)
  exact ((eqIdx_bounded rI h1 i).times (rangeSum_bounded rLane h2 _ _)).mul
    (sides_bounded g hg (k _) (k _) (k _)) (by omega)

/-! ## Coordinates of degree at most one -/

/-- Every entry has degree at most one: a coordinate or a padding zero. -/
def U (ps : List (Co ι)) : Prop := ∀ p ∈ ps, p.2 ≤ 1

theorem U.take {ps : List (Co ι)} (h : U ps) (n : Nat) : U (ps.take n) :=
  fun p hp => h p (List.mem_of_mem_take hp)
theorem U.drop {ps : List (Co ι)} (h : U ps) (n : Nat) : U (ps.drop n) :=
  fun p hp => h p (List.mem_of_mem_drop hp)
theorem U.append {ps qs : List (Co ι)} (h : U ps) (h' : U qs) : U (ps ++ qs) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · exact h' p hp

theorem U.getD {ps : List (Co ι)} (h : U ps) (k : Nat) : (ps.getD k zeroCo).2 ≤ 1 := by
  induction ps generalizing k with
  | nil => simp [zeroCo]
  | cons p ps ih =>
    cases k with
    | zero => exact h p (List.mem_cons_self ..)
    | succ k => simpa using ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) k

theorem dsum_le {ps : List (Co ι)} (h : U ps) : dsum ps ≤ ps.length := dsum_le_length h

theorem dsum_le_of {ps : List (Co ι)} (h : U ps) {n : Nat} (hl : ps.length ≤ n) : dsum ps ≤ n :=
  Nat.le_trans (dsum_le h) hl

theorem selected_le (l : List Nat) (q : Nat → Bool) (f : Nat → Nat) (hf : ∀ b, f b ≤ 1) :
    (l.map fun b => if q b then f b else 0).sum ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := hf b
    cases hq : q b <;> simp [hq] <;> omega

theorem scaleDeg_le {ps : List (Co ι)} (h : U ps) (j : Nat) :
    scaleDeg ps j ≤ (List.range 8).countP fun b => j.testBit b :=
  selected_le _ _ _ fun b => h.getD b

theorem monoDeg_le {ps : List (Co ι)} (h : U ps) (w i : Nat) : monoDeg ps w i ≤ w := by
  have a := selected_le (List.range w) (fun b => i.testBit b) _ fun b => h.getD b
  have b := List.countP_le_length (p := fun b => i.testBit b) (l := List.range w)
  simp only [List.length_range] at b
  unfold monoDeg; omega

theorem countP_ge_four (w : Nat) : (List.range w).countP (fun b => decide (4 ≤ b)) = w - 4 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : 4 ≤ w <;> simp [h] <;> omega

theorem monoDeg_block {ps : List (Co ι)} (h : U ps) (w p : Nat) : monoDeg ps w (16 * p) ≤ w - 4 := by
  have a := selected_le (List.range w) (fun b => (16 * p).testBit b) _ fun b => h.getD b
  have b : (List.range w).countP (fun b => (16 * p).testBit b) ≤
      (List.range w).countP (fun b => decide (4 ≤ b)) := by
    apply List.countP_mono_left
    intro b _ hb
    have e : 16 * p = p * 2 ^ 4 := by omega
    rw [e, Nat.testBit_mul_two_pow] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simpa using hb.1
  rw [countP_ge_four] at b
  unfold monoDeg; omega

/-! ## Links -/

theorem strided_bounded (tauL rhoHi : List (Co ι)) (h1 : Good tauL) (h2 : Good rhoHi)
    (base stride count : Nat) :
    Bounded (dsum tauL + dsum rhoHi) (fun x => strided (vals tauL x) (vals rhoHi x) base stride count) := by
  simp only [strided, ← vals_drop, ← vals_take, vals_length, padTo_vals]
  refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
  have e := dsum_take_drop rhoHi stride
  have sh := shifted_bounded _ _ (padCo_good h1 (max tauL.length (rhoHi.drop stride).length))
    (padCo_good (h2.drop stride) (max tauL.length (rhoHi.drop stride).length)) 0 (base / 2 ^ stride) count
  rw [dsum_padCo, dsum_padCo] at sh
  exact ((eqIdx_bounded _ (h2.take stride) _).times sh).le (by omega)

/-- The degree of the static incidence. -/
def linkDeg (tauR tauL tauP rhoHi : List (Co ι)) (betaT : Nat) : Nat :=
  betaT + dsum tauR + dsum tauL + dsum tauP + dsum rhoHi

theorem linkWeight_bounded (k : Key) (tauR tauL tauP rhoHi : List (Co ι)) (betaT : Co ι)
    (h1 : Good tauR) (h2 : Good tauL) (h3 : Good tauP) (h4 : Good rhoHi) (hb : Bounded betaT.2 betaT.1) :
    Bounded (linkDeg tauR tauL tauP rhoHi betaT.2)
      (fun x => linkWeight k (vals tauR x) (vals tauL x) (vals tauP x) (betaT.1 x) (vals rhoHi x)) := by
  simp only [linkWeight, vals_length]
  have st (a b c : Nat) := strided_bounded tauL rhoHi h2 h4 a b c
  refine Bounded.add ?_ ?_
  · refine sumMap_bounded _ _ fun ⟨r, ri⟩ _ => ?_
    refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
    have inner : Bounded (dsum tauL + (dsum tauP + dsum rhoHi)) (fun x =>
        if r.count = 1 ∧ rhoHi.length ≤ 26 then
          eqIdx (vals tauL x) 0 * sumMap r.pairs.zipIdx (fun ((sw, dw), pi) =>
            eqIdx (vals tauP x) pi *
              (eqIdx (vals rhoHi x) (k.layout.wordStart r.srcSeg + r.srcBase + sw) +
                eqIdx (vals rhoHi x) (k.layout.wordStart r.dstSeg + r.dstBase + dw)))
        else
          sumMap r.pairs.zipIdx (fun ((sw, dw), pi) =>
            eqIdx (vals tauP x) pi *
              (strided (vals tauL x) (vals rhoHi x) (k.layout.wordStart r.srcSeg + r.srcBase + sw)
                  r.srcStride r.count +
                strided (vals tauL x) (vals rhoHi x) (k.layout.wordStart r.dstSeg + r.dstBase + dw)
                  r.dstStride r.count))) := by
      refine Bounded.ite _ (fun _ => ?_) (fun _ => ?_)
      · refine (eqIdx_bounded tauL h2 0).times
          (sumMap_bounded (d := dsum tauP + dsum rhoHi) _ _ fun ⟨⟨sw, dw⟩, pi⟩ _ => ?_)
        exact (eqIdx_bounded tauP h3 pi).times ((eqIdx_bounded rhoHi h4 _).add (eqIdx_bounded rhoHi h4 _))
      · refine (sumMap_bounded _ _ fun ⟨⟨sw, dw⟩, pi⟩ _ => ?_).le (Nat.le_refl _)
        exact ((eqIdx_bounded tauP h3 pi).times ((st _ _ _).add (st _ _ _))).le (by omega)
    exact ((eqIdx_bounded tauR h1 ri).times inner).le (by unfold linkDeg; omega)
  · refine sumMap_bounded _ _ fun ⟨t, ti⟩ _ => ?_
    refine Bounded.ite _ (fun _ => zero_bounded _) fun _ => ?_
    have inner := sumMap_bounded (ι := ι) (d := dsum tauP + (dsum tauL + dsum rhoHi)) t.triples.zipIdx
      (fun (q : (Nat × Nat × Nat) × Nat) x => eqIdx (vals tauP x) q.2 *
        (strided (vals tauL x) (vals rhoHi x) (k.layout.wordStart t.aSeg + t.aBase + q.1.1) t.aStride t.count +
          strided (vals tauL x) (vals rhoHi x) (k.layout.wordStart t.bSeg + t.bBase + q.1.2.1) t.bStride t.count +
          strided (vals tauL x) (vals rhoHi x) (k.layout.wordStart t.cSeg + t.cBase + q.1.2.2) t.cStride t.count))
      fun q _ => (eqIdx_bounded tauP h3 q.2).times (((st _ _ _).add (st _ _ _)).add (st _ _ _))
    exact ((hb.times (eqIdx_bounded tauR h1 ti)).times inner).le (by unfold linkDeg; omega)

theorem dynWeight_bounded (k : Key) (tauR rhoHi : List (Co ι)) (h1 : Good tauR) (h2 : Good rhoHi) :
    Bounded (dsum tauR + dsum rhoHi) (fun x => dynWeight k (vals tauR x) (vals rhoHi x)) := by
  unfold dynWeight
  exact sumMap_bounded _ _ fun ⟨wp, fi⟩ _ => (eqIdx_bounded tauR h1 fi).times (eqIdx_bounded rhoHi h2 wp)

/-! ## FFT -/

theorem vals_append (ps qs : List (Co ι)) (x : ι → E) : vals (ps ++ qs) x = vals ps x ++ vals qs x := by
  simp [vals]

theorem Good.append {ps qs : List (Co ι)} (h : Good ps) (h' : Good qs) : Good (ps ++ qs) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · exact h' p hp

theorem basisDeg_le (ps : List (Co ι)) : basisDeg ps ≤ dsum ps := by
  have := dsum_three ps 6 3; unfold basisDeg; omega

theorem dsum_append (ps qs : List (Co ι)) : dsum (ps ++ qs) = dsum ps + dsum qs := by
  simp [dsum]

set_option linter.unusedSimpArgs false in
-- `Bool.false_eq_true` serves the planar order only.
theorem fftWeight_bounded (c : Consts E) (L : Layout) (f : Fft) (r0 rB rC rho : List (Co ι))
    (sCw sCo : Co ι) (g0 : Good r0) (gB : Good rB) (gC : Good rC) (g : Good rho)
    (u0 : U r0) (uB : U rB) (uC : U rC) (u : U rho)
    (h1 : Bounded sCw.2 sCw.1) (h2 : Bounded sCo.2 sCo.1)
    (hcw : (L.seg f.cwSeg).vars = 9 + f.dFinal + f.batchVars) (hcwn : (L.seg f.cwSeg).vars ≤ rho.length)
    (hco : 9 + f.finalVars + f.batchVars ≤ (L.seg f.coeffsSeg).vars)
    (hcon : (L.seg f.coeffsSeg).vars ≤ rho.length) :
    Bounded (max sCw.2 sCo.2 + rho.length)
      (fun x => fftWeight c L f (vals r0 x) (vals rB x) (vals rC x) (vals rho x) (sCw.1 x) (sCo.1 x)) := by
  have pair (ps qs : List (Co ι)) (hp : Good ps) (hq : Good qs) (up : U ps) (uq : U qs) :
      Bounded qs.length (fun x => eqPair (vals ps x) (vals qs x)) :=
    (eqPair_bounded ps qs hp hq).le (Nat.le_trans (dpair_le_length ps qs up uq) (Nat.min_le_right _ _))
  have len (ps : List (Co ι)) (up : U ps) (gp : Good ps) (i : Nat) :
      Bounded ps.length (fun x => eqIdx (vals ps x) i) := (eqIdx_bounded ps gp i).le (dsum_le up)
  have sel (seg : Nat) : Bounded (rho.length - (L.seg seg).vars) (fun x => segSel L seg (vals rho x)) :=
    (segSel_bounded L seg rho g).le (dsum_le_of (u.drop _) (by simp))
  have basis (ps : List (Co ι)) (gp : Good ps) (up : U ps) :
      Bounded ps.length (fun x => tildeBeta c 0 (vals ps x)) :=
    (tildeBeta_bounded c 0 ps gp).le (Nat.le_trans (basisDeg_le ps) (dsum_le up))
  unfold fftWeight
  cases ht : f.tuple <;>
  · simp only [ht, ← vals_take, ← vals_drop, ← vals_append, Bool.false_eq_true, ↓reduceIte]
    refine (Bounded.plus (d := sCw.2 + rho.length) (n := sCo.2 + rho.length) ?_ ?_).le (by omega)
    · refine ((((h1.times (sel f.cwSeg)).times (pair rB _ gB ((g.drop _).take _) uB ((u.drop _).take _))).times
        (pair r0 _ g0 ((g.drop _).take _) u0 ((u.drop _).take _))).times
        (basis _ ((g.take 6).append ((g.drop _).take 3)) ((u.take 6).append ((u.drop _).take 3)))).le ?_
      simp only [List.length_take, List.length_drop, List.length_append, Fft.dFinal] at hcw ⊢
      omega
    · refine (((((h2.times (sel f.coeffsSeg)).times (len _ ((u.drop _).take _) ((g.drop _).take _) _)).times
        (pair rB _ gB ((g.drop _).take _) uB ((u.drop _).take _))).times
        (basis _ (g.take 9) (u.take 9))).times
        (pair rC _ gC ((g.drop _).take _) uC ((u.drop _).take _))).le ?_
      simp only [List.length_take, List.length_drop]
      omega

/-! ## Transcript and squeeze -/

theorem foldr_max_ge (a : Nat) (l : List Nat) : a ≤ (a :: l).foldr max 0 := by
  simp only [List.foldr_cons]; exact Nat.le_max_left _ _

theorem bitsOf_ge (a : Nat) (rest : List Nat) (h : 16 ≤ a) : 4 ≤ bitsOf ((a :: rest).foldr max 0 - 1) := by
  have hm := foldr_max_ge a rest
  unfold bitsOf
  split
  · omega
  · have : 3 ≤ Nat.log2 ((a :: rest).foldr max 0 - 1) := (Nat.le_log2 (by omega)).2 (by simp; omega)
    omega

theorem liftWidth_ge (t : Transcript) (h : 0 < t.tCalls) : 4 ≤ t.liftWidth :=
  bitsOf_ge _ _ (by omega)

theorem trWeight_bounded (c : Consts E) (L : Layout) (t : Transcript) (ladder rho : List (Co ι))
    (eta : Co ι) (gl : Good ladder) (g : Good rho) (ul : U ladder) (u : U rho)
    (he : Bounded eta.2 eta.1) (he1 : eta.2 ≤ 1) (hn : 11 ≤ rho.length) :
    Bounded (rho.length + t.liftWidth)
      (fun x => trWeight c L t (vals ladder x) (eta.1 x) (vals rho x)) := by
  have mono' (i : Nat) : Bounded t.liftWidth (fun x => mono (vals ladder x) t.liftWidth i) :=
    (mono_bounded ladder gl _ i).le (monoDeg_le ul _ _)
  have hi (i : Nat) : Bounded (rho.length - 6) (fun x => eqIdx (vals (rho.drop 6) x) i) :=
    (eqIdx_bounded _ (g.drop 6) i).le (dsum_le_of (u.drop 6) (by simp))
  have lane (i : Nat) : Bounded (rho.length - 11) (fun x => eqIdx (vals (rho.drop 11) x) i) :=
    (eqIdx_bounded _ (g.drop 11) i).le (dsum_le_of (u.drop 11) (by simp))
  have gd (k : Nat) := getD_bounded g k
  have gl' (k : Nat) := getD_bounded gl k
  have tg : Bounded 6 (fun x => tildeGf c 0 (vals rho x)) :=
    (tildeGf_bounded c 0 rho g).le (dsum_le_of (u.take 6) (n := 6) (by simp only [List.length_take]; omega))
  simp only [trWeight, ← vals_drop, ← vals_take]
  refine tg.mul (b := rho.length - 6 + t.liftWidth) (Bounded.add (Bounded.add ?_ ?_) ?_) (by omega)
  · refine Bounded.ite _ (fun _ => zero_bounded _) fun hc => ?_
    have w4 := liftWidth_ge t (by omega)
    refine Bounded.mul (a := 9) (b := t.liftWidth - 4 + (rho.length - 11)) ?_ ?_ (by omega)
    · refine Bounded.add ?_ ?_
      · refine Bounded.mul (a := 1) (b := 8) ((one_bounded 1).add ((gd 10).le (u.getD 10))) ?_ (by omega)
        refine (prodMap_bounded _ _ (fun _ => 2) fun i _ => ?_).le (by decide)
        have h1 := u.getD (6 + i)
        have h2 := ul.getD i
        exact ((one_bounded 2).add ((gd _).le (by omega))).add ((gd _).mul (gl' _) (by omega))
      · have := dsum_le_of ((u.drop 6).take 5) (n := 5) (by simp only [List.length_take]; omega)
        exact he.mul (eqIdx_bounded _ ((g.drop 6).take 5) 16) (by omega)
    · refine sumMap_bounded _ _ fun p _ => ?_
      refine Bounded.mul (a := t.liftWidth - 4) (b := rho.length - 11)
        ((mono_bounded ladder gl _ _).le (monoDeg_block ul _ p)) ?_ (by omega)
      exact (lane _).add (Bounded.ite _ (fun _ => zero_bounded _) fun _ => lane _)
  · refine sumMap_bounded _ _ fun s _ => sumMap_bounded _ _ fun i _ => sumMap_bounded _ _ fun j _ => ?_
    exact (mono' _).mul (hi _) (by omega)
  · cases t.table with
    | none => exact zero_bounded _
    | some tab =>
      refine sumMap_bounded _ _ fun e _ => sumMap_bounded _ _ fun j _ => ?_
      refine Bounded.mul (a := t.liftWidth) ?_ (hi _) (by omega)
      exact sumMap_bounded _ _ fun o _ => sumMap_bounded _ _ fun i _ => mono' _

theorem trTarget_bounded (c : Consts E) (t : Transcript) (ladder : List (Co ι)) (eta : Co ι)
    (gl : Good ladder) (ul : U ladder) (he : Bounded eta.2 eta.1) (he1 : eta.2 ≤ 1) :
    Bounded (t.liftWidth + 1) (fun x => trTarget c t (vals ladder x) (eta.1 x)) := by
  have mono' (i : Nat) : Bounded t.liftWidth (fun x => mono (vals ladder x) t.liftWidth i) :=
    (mono_bounded ladder gl _ i).le (monoDeg_le ul _ _)
  have k (w : UInt64) := const_bounded (ι := ι) 0 (c.gf w)
  unfold trTarget
  refine Bounded.add (Bounded.add ?_ ?_) ?_
  · refine sumMap_bounded _ _ fun ⟨base, ws⟩ _ => sumMap_bounded _ _ fun ⟨word, j⟩ _ => ?_
    exact Bounded.ite _ (fun _ => zero_bounded _) (fun _ => ((mono' _).times (k _)).le (by omega))
  · have top := sumMap_bounded (ι := ι) (d := t.liftWidth) (List.range t.tCalls)
      (fun p x => mono (vals ladder x) t.liftWidth (p * 16)) fun p _ => mono' _
    exact ((top.times he).times (k _)).le (by omega)
  · refine Bounded.mul (a := t.liftWidth + 1) (b := 0) ?_ (k _) (by omega)
    refine sumMap_bounded _ _ fun r _ => sumMap_bounded _ _ fun i _ => ?_
    exact Bounded.ite _ (fun _ => he.mul (mono' _) (by omega)) (fun _ => (mono' _).le (by omega))

theorem sqWeight_bounded (c : Consts E) (L : Layout) (s : Squeeze) (ladder rho : List (Co ι))
    (gl : Good ladder) (g : Good rho) (ul : U ladder) (u : U rho) (hn : 6 ≤ rho.length) :
    Bounded (rho.length + s.liftWidth) (fun x => sqWeight c L s (vals ladder x) (vals rho x)) := by
  have mono' (i : Nat) : Bounded s.liftWidth (fun x => mono (vals ladder x) s.liftWidth i) :=
    (mono_bounded ladder gl _ i).le (monoDeg_le ul _ _)
  have hi (i : Nat) : Bounded (rho.length - 6) (fun x => eqIdx (vals (rho.drop 6) x) i) :=
    (eqIdx_bounded _ (g.drop 6) i).le (dsum_le_of (u.drop 6) (by simp))
  simp only [sqWeight, ← vals_drop]
  have tg := (tildeGf_bounded c 0 rho g).le (dsum_le_of (u.take 6) (n := 6) (by simp only [List.length_take]; omega))
  refine tg.mul (Bounded.add ?_ ?_) (by omega : 6 + (rho.length - 6 + s.liftWidth) ≤ _)
  · exact sumMap_bounded _ _ fun r _ => sumMap_bounded _ _ fun i _ => sumMap_bounded _ _ fun j _ =>
      (hi _).times (mono' _)
  · exact sumMap_bounded _ _ fun d _ => sumMap_bounded _ _ fun i _ => sumMap_bounded _ _ fun j _ =>
      (hi _).times (mono' _)

/-! ## The table of `docs/notes/cycle-degree.md` and its envelope -/

/-- Set bits of `j` below 8. -/
def popcount (j : Nat) : Nat := (List.range 8).countP fun b => j.testBit b

/-- Every scale index of a registration is at most `128 + 8`; such an
    index has at most seven set bits. -/
theorem popcount_le : ∀ j, j ≤ 140 → popcount j ≤ 7 := by
  intro j hj
  have : ∀ j < 141, popcount j ≤ 7 := by decide
  exact this j (by omega)

/-- What `Maps::check` admits (`cycle.rs`; `docs/notes/cycle-degree.md`,
    "Registration conditions"). `outer`, `segment` and `lift` are the
    largest of each over the key. `liftTr` is at most the transcript powers
    the registration's fresh point carries (`cycle::Form::lift`), which are
    at most 18: the 16,384 Keccak rows of a 28-variable table are at most
    that many permutation calls, of 16 stream words each. The squeeze
    stream has sixteen powers. -/
structure Envelope where
  n : Nat
  N : Nat
  R : Nat
  outer : Nat
  segment : Nat
  liftTr : Nat
  liftSq : Nat
  /-- The most prior claims a key's unified argument takes. -/
  P : Nat
  n_le : n ≤ 28
  N_le : N ≤ 128
  P_le : P ≤ 8
  R_le : R ≤ 43
  outer_le : outer ≤ 31
  segment_le : segment ≤ n
  liftTr_le : liftTr ≤ 18
  liftSq_le : liftSq ≤ 16

/-- The note's per-contribution table for a scale index `j`: word or
    extension algebra, extension tail, static links and pin weight, FFT
    codeword and coefficients (with a block coordinate), transcript,
    squeeze. -/
def rowBounds (e : Envelope) (j : Nat) : List Nat :=
  [popcount j + e.n + 2 + e.outer, popcount j + e.n - 3 + e.segment, popcount j + e.n + 1 + e.R,
   popcount j + e.n + 1, popcount j + e.n + e.liftTr, popcount j + e.n + e.liftSq]

/-- **Every row of the table is at most 79** for every registration inside
    the envelope and every scale index it uses. -/
theorem row_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) : ∀ b ∈ rowBounds e j, b ≤ 79 := by
  have hp := popcount_le j (by have := e.N_le; have := e.P_le; omega)
  have := e.n_le; have := e.R_le; have := e.outer_le; have := e.segment_le
  have := e.liftTr_le; have := e.liftSq_le
  intro b hb
  simp only [rowBounds, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The largest row over every scale index the registration uses. -/
def tableMax (e : Envelope) : Nat := ((List.range (e.N + e.P + 5)).flatMap (rowBounds e)).foldl max 0

theorem foldl_max_le (xs : List Nat) (a c : Nat) (ha : a ≤ c) (h : ∀ b ∈ xs, b ≤ c) : xs.foldl max a ≤ c := by
  induction xs generalizing a with
  | nil => simpa
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.2 ⟨ha, h y (by simp)⟩) fun b hb => h b (by simp [hb])

theorem le_foldl_max (xs : List Nat) (a b : Nat) (h : b ∈ xs) : b ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge ys _)
    · exact ih _ h
where
  foldl_max_ge (ys : List Nat) (a : Nat) : a ≤ ys.foldl max a := by
    induction ys generalizing a with
    | nil => exact Nat.le_refl _
    | cons z zs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- **The table's maximum is at most 79** inside the envelope. -/
theorem tableMax_le (e : Envelope) : tableMax e ≤ 79 :=
  foldl_max_le _ 0 79 (by decide) fun b hb => by
    obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
    exact row_le e j (by have := List.mem_range.1 hj; omega) b hb

/-- Every row of every scale index the registration uses is at most the table's maximum. -/
theorem le_tableMax (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) (b : Nat) (hb : b ∈ rowBounds e j) :
    b ≤ tableMax e :=
  le_foldl_max _ 0 b (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), hb⟩)

theorem row0_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) :
    popcount j + e.n + 2 + e.outer ≤ tableMax e := le_tableMax e j hj _ (by simp [rowBounds])
theorem row1_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) :
    popcount j + e.n - 3 + e.segment ≤ tableMax e := le_tableMax e j hj _ (by simp [rowBounds])
theorem row2_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) :
    popcount j + e.n + 1 + e.R ≤ tableMax e := le_tableMax e j hj _ (by simp [rowBounds])
theorem row3_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) :
    popcount j + e.n + 1 ≤ tableMax e := le_tableMax e j hj _ (by simp [rowBounds])
theorem row4_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) :
    popcount j + e.n + e.liftTr ≤ tableMax e := le_tableMax e j hj _ (by simp [rowBounds])
theorem row5_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + e.P + 4) :
    popcount j + e.n + e.liftSq ≤ tableMax e := le_tableMax e j hj _ (by simp [rowBounds])

/-! ## One key -/

/-- The point whose coordinates are the maps of `P` at `x`. -/
def _root_.PanZk.Zkvm.KeyWeight.Point.at (P : Point (Co ι)) (x : ι → E) : Point E where
  outer := vals P.outer x
  r0 := vals P.r0 x
  rBatch := vals P.rBatch x
  rCoeffs := vals P.rCoeffs x
  rho := vals P.rho x
  gammaW := P.gammaW.1 x
  gammaBe := P.gammaBe.1 x
  tailBit := vals P.tailBit x
  tailSlot := vals P.tailSlot x
  tailLane := vals P.tailLane x
  tauB := vals P.tauB x
  tauR := vals P.tauR x
  tauL := vals P.tauL x
  tauP := vals P.tauP x
  betaT := P.betaT.1 x
  betaF := P.betaF.1 x
  eta := P.eta.1 x
  alpha := vals P.alpha x
  zeta := vals P.zeta x
  squeeze := vals P.squeeze x

/-- A list of maps of degree at most one. -/
def GU (ps : List (Co ι)) : Prop := Good ps ∧ U ps

/-- A map of degree at most one. -/
def SU (p : Co ι) : Prop := Bounded p.2 p.1 ∧ p.2 ≤ 1

/-- Every coordinate of the point is a map of degree at most one: a query
    coordinate (affine along every line) or a constant. -/
structure _root_.PanZk.Zkvm.KeyWeight.Point.Ok (P : Point (Co ι)) : Prop where
  outer : GU P.outer
  r0 : GU P.r0
  rBatch : GU P.rBatch
  rCoeffs : GU P.rCoeffs
  rho : GU P.rho
  gammaW : SU P.gammaW
  gammaBe : SU P.gammaBe
  tailBit : GU P.tailBit
  tailSlot : GU P.tailSlot
  tailLane : GU P.tailLane
  tauB : GU P.tauB
  tauR : GU P.tauR
  tauL : GU P.tauL
  tauP : GU P.tauP
  betaT : SU P.betaT
  betaF : SU P.betaF
  eta : SU P.eta
  alpha : GU P.alpha
  zeta : GU P.zeta
  squeeze : GU P.squeeze

/-- A coordinate that the verifier draws or the statement has: one coordinate of the play, or a constant. -/
def Drawn (p : Co ι) : Prop := (∃ i, p = (fun x => x i, 1)) ∨ ∃ a, p = (fun _ => a, 0)

theorem Drawn.coord (i : ι) : Drawn ((fun x => x i, 1) : Co ι) := .inl ⟨i, rfl⟩
theorem Drawn.const (a : E) : Drawn ((fun _ => a, 0) : Co ι) := .inr ⟨a, rfl⟩

theorem Drawn.affine {p : Co ι} (h : Drawn p) : SU p := by
  rcases h with ⟨i, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨LineFold.coord i, Nat.le_refl 1⟩
  · exact ⟨LineFold.const a, Nat.zero_le 1⟩

/-- The coordinates of a point, all of them. -/
def _root_.PanZk.Zkvm.KeyWeight.Point.all {R : Type} (P : Point R) : List R :=
  P.outer ++ P.r0 ++ P.rBatch ++ P.rCoeffs ++ P.rho ++ [P.gammaW, P.gammaBe] ++ P.tailBit ++ P.tailSlot ++ P.tailLane ++ P.tauB ++ P.tauR ++
    P.tauL ++ P.tauP ++ [P.betaT, P.betaF, P.eta] ++ P.alpha ++ P.zeta ++ P.squeeze

/-- **A point whose coordinates are drawn has them all of degree at most one along every line.** -/
theorem _root_.PanZk.Zkvm.KeyWeight.Point.ok_of_drawn {P : Point (Co ι)} (h : ∀ p ∈ P.all, Drawn p) : P.Ok := by
  have one : ∀ p, p ∈ P.all → SU p := fun p hp => (h p hp).affine
  have list : ∀ ps : List (Co ι), (∀ p ∈ ps, p ∈ P.all) → GU ps := fun ps sub =>
    ⟨fun p hp => (one p (sub p hp)).1, fun p hp => (one p (sub p hp)).2⟩
  constructor <;> first
    | (apply list; intro p hp; simp [KeyWeight.Point.all, hp]; done)
    | (apply one; simp [KeyWeight.Point.all]; done)

/-- What `Maps::check` and the validation of a key fix about it, for a
    table of `n` variables, inside the envelope `e`. -/
structure _root_.PanZk.Zkvm.KeyWeight.Key.Fits (k : Key) (e : Envelope) (n : Nat) : Prop where
  n_le : n ≤ e.n
  n_ge : 11 ≤ n
  N_le : k.regions ≤ e.N
  P_le : k.priors ≤ e.P
  wordOuter : ∀ r ∈ k.words, r.outerVars ≤ e.outer
  wordSeg : ∀ r ∈ k.words, r.segVars = (k.layout.seg r.region.seg).vars
  wordCross : ∀ r ∈ k.words, ∀ row ∈ r.region.rows, ∀ bc, row.cross = some bc →
    (k.layout.seg bc.seg).vars = 6 + bc.wordVars + bc.laneVars
  extOuter : ∀ r ∈ k.exts, r.outerVars ≤ e.outer
  extSeg : ∀ r ∈ k.exts, r.segVars = (k.layout.seg r.seg).vars
  extWidth : ∀ r ∈ k.exts, r.segVars ≤ e.segment
  cw : (k.layout.seg k.fft.cwSeg).vars = 9 + k.fft.dFinal + k.fft.batchVars
  cw_le : (k.layout.seg k.fft.cwSeg).vars ≤ n
  coeffs : 9 + k.fft.finalVars + k.fft.batchVars ≤ (k.layout.seg k.fft.coeffsSeg).vars
  coeffs_le : (k.layout.seg k.fft.coeffsSeg).vars ≤ n
  liftTr : k.transcript.liftWidth ≤ e.liftTr
  liftSq : k.squeeze.liftWidth ≤ e.liftSq

theorem mem_zipIdx {α : Type} {xs : List α} {a : α} {m : Nat} (h : (a, m) ∈ xs.zipIdx) :
    a ∈ xs ∧ m < xs.length := by
  refine ⟨List.fst_mem_of_mem_zipIdx h, ?_⟩
  have := List.snd_lt_of_mem_zipIdx h
  simpa using this

theorem take_le {ps : List (Co ι)} (h : U ps) (n : Nat) : dsum (ps.take n) ≤ n :=
  dsum_le_of (h.take n) (by simp only [List.length_take]; omega)

theorem drop_le {ps : List (Co ι)} (h : U ps) (n : Nat) : dsum (ps.drop n) ≤ ps.length - n :=
  dsum_le_of (h.drop n) (by simp)

/-- **A key's weight stays within the table.** For every key inside the
    envelope `e` and every point whose coordinates have degree at most one
    along lines, the weight `Key.weight` has degree at most `tableMax e`
    along every line, for any constants. -/
theorem key_weight (c : Consts E) (k : Key) (e : Envelope) (P : Point (Co ι)) (hP : P.Ok)
    (hk : k.Fits e P.rho.length) (hR : P.tauR.length + P.tauL.length + P.tauP.length ≤ e.R) :
    Bounded (tableMax e) (fun x => k.weight c (P.at x)) := by
  obtain ⟨⟨gO, uO⟩, ⟨g0, u0⟩, ⟨gB, uB⟩, ⟨gC, uC⟩, ⟨g, u⟩, ⟨hgw, hgw1⟩, ⟨hgb, hgb1⟩, ⟨gTb, uTb⟩,
    ⟨gTs, uTs⟩, ⟨gTl, uTl⟩, ⟨gtB, utB⟩, ⟨gtR, utR⟩, ⟨gtL, utL⟩, ⟨gtP, utP⟩, ⟨hbt, hbt1⟩, ⟨hbf, hbf1⟩,
    ⟨he, he1⟩, ⟨gA, uA⟩, ⟨gZ, uZ⟩, ⟨gS, uS⟩⟩ := hP
  have hn := hk.n_le
  have hn11 := hk.n_ge
  have hN := hk.N_le
  have hP := hk.P_le
  have sc (j : Nat) : Bounded (popcount j) (fun x => scale (vals P.alpha x) j) :=
    (scale_bounded P.alpha gA j).le (scaleDeg_le uA j)
  simp only [Key.weight, KeyWeight.Point.at, WordRegion.rI, WordRegion.rLane, Region.rI, Region.rLane,
    ← vals_take, ← vals_drop]
  refine Bounded.add (Bounded.add (Bounded.add (Bounded.add (Bounded.add ?_ ?_) ?_) ?_) ?_) ?_
  · -- word regions
    refine sumMap_bounded _ _ fun ⟨r, m⟩ hm => ?_
    obtain ⟨hr, hml⟩ := mem_zipIdx hm
    have ww := wordWeight_bounded r.region (P.outer.take 6) ((P.outer.drop 6).take r.rowVars)
      ((P.outer.drop (6 + r.rowVars)).take r.region.laneVars) (P.rho.take r.segVars) P.gammaW
      (gO.take 6) ((gO.drop 6).take _) ((gO.drop _).take _) (g.take _) hgw
    have wc := wordCross_bounded k.layout r.region (P.outer.take 6) ((P.outer.drop 6).take r.rowVars)
      ((P.outer.drop (6 + r.rowVars)).take r.region.laneVars) P.rho P.gammaW
      (gO.take 6) ((gO.drop 6).take _) ((gO.drop _).take _) g hgw (hk.wordCross r hr)
    have ss := segSel_bounded k.layout r.region.seg P.rho g
    have row := row0_le e (k.priors + m) (by simp [Key.regions] at hN; omega)
    have hseg := hk.wordSeg r hr
    have hout := hk.wordOuter r hr
    have e1 : dsum (P.rho.take r.segVars) + dsum (P.rho.drop (k.layout.seg r.region.seg).vars) =
        dsum P.rho := by rw [← hseg]; exact dsum_take_drop _ _
    have := drop_le u (k.layout.seg r.region.seg).vars
    have := dsum_le u
    have := take_le uO 6
    have := take_le (uO.drop 6) r.rowVars
    have := take_le (uO.drop (6 + r.rowVars)) r.region.laneVars
    unfold WordRegion.outerVars at hout
    refine ((sc (k.priors + m)).times ((ss.times ww).plus wc)).le ?_
    simp only [Nat.max_def]
    split <;> omega
  · -- extension regions
    refine sumMap_bounded _ _ fun ⟨r, m⟩ hm => ?_
    obtain ⟨hr, hml⟩ := mem_zipIdx hm
    have ew := extWeight_bounded c r (P.outer.take r.rowVars) ((P.outer.drop r.rowVars).take r.laneVars)
      (P.tailBit.take 9) (P.tailSlot.take r.slotVars) (P.tailLane.take r.laneVars) (P.rho.take r.segVars)
      P.gammaBe (gO.take _) ((gO.drop _).take _) (gTb.take 9) (gTs.take _) (gTl.take _) (g.take _) hgb
    have ss := segSel_bounded k.layout r.seg P.rho g
    have row0 := row0_le e (k.priors + k.words.length + m) (by simp [Key.regions] at hN; omega)
    have row1 := row1_le e (k.priors + k.words.length + m) (by simp [Key.regions] at hN; omega)
    have hseg := hk.extSeg r hr
    have hout := hk.extOuter r hr
    have hwid := hk.extWidth r hr
    have e1 : dsum (P.rho.take r.segVars) + dsum (P.rho.drop (k.layout.seg r.seg).vars) =
        dsum P.rho := by rw [← hseg]; exact dsum_take_drop _ _
    have := drop_le u (k.layout.seg r.seg).vars
    have := dsum_le u
    have := take_le uO r.rowVars
    have := take_le (uO.drop r.rowVars) r.laneVars
    -- the tail
    have hsv : r.segVars = 9 + r.slotVars + r.laneVars := rfl
    have t1 := take_le uTs r.slotVars
    have t2 := take_le uTl r.laneVars
    have t3 := take_le ((u.take r.segVars).drop 9) r.slotVars
    have t4 : dsum ((P.rho.take r.segVars).drop (9 + r.slotVars)) ≤ r.laneVars :=
      Nat.le_trans (drop_le (u.take r.segVars) (9 + r.slotVars)) (by simp only [List.length_take]; omega)
    have t5 : dpair ((P.tailBit.take 9).take 6) (((P.rho.take r.segVars).take 9).take 6) ≤ 6 :=
      Nat.le_trans (dpair_le_length _ _ ((uTb.take 9).take 6) (((u.take r.segVars).take 9).take 6))
        (by simp only [List.length_take]; omega)
    have t6 := take_le ((uTb.take 9).drop 6) 3
    have t7 := take_le (((u.take r.segVars).take 9).drop 6) 3
    have hen := e.segment_le
    unfold extRowsDeg extTailDeg at ew
    unfold Region.outerVars at hout
    refine (((sc _).times ss).times ew).le ?_
    simp only [Nat.max_def]
    split <;> omega
  · -- links
    have lw := linkWeight_bounded k P.tauR P.tauL P.tauP (P.rho.drop 6) P.betaT gtR gtL gtP (g.drop 6) hbt
    have dw := dynWeight_bounded k P.tauR (P.rho.drop 6) gtR (g.drop 6)
    have pb := eqPair_bounded P.tauB (P.rho.take 6) gtB (g.take 6)
    have tg := tildeGf_bounded c 0 P.rho g
    have row := row2_le e (k.regions + k.priors) (by omega)
    have := dpair_le_length P.tauB (P.rho.take 6) utB (u.take 6)
    have := drop_le u 6
    have := take_le u 6
    have := dsum_le utR
    have := dsum_le utL
    have := dsum_le utP
    have : (P.rho.take 6).length ≤ 6 := by simp; omega
    unfold linkDeg at lw
    refine ((sc _).times ((pb.times lw).plus ((hbf.times tg).times dw))).le ?_
    simp only [Nat.max_def]
    split <;> omega
  · -- FFT
    have fw := fftWeight_bounded c k.layout k.fft P.r0 P.rBatch P.rCoeffs P.rho
      ((fun x => scale (vals P.alpha x) (k.regions + k.priors + 1)), popcount (k.regions + k.priors + 1))
      ((fun x => scale (vals P.alpha x) (k.regions + k.priors + 2)), popcount (k.regions + k.priors + 2))
      g0 gB gC g u0 uB uC u (sc _) (sc _) hk.cw hk.cw_le hk.coeffs hk.coeffs_le
    have r5 := row3_le e (k.regions + k.priors + 1) (by omega)
    have r6 := row3_le e (k.regions + k.priors + 2) (by omega)
    exact fw.le (by simp only at r5 r6 ⊢; omega)
  · -- transcript
    have tw := trWeight_bounded c k.layout k.transcript P.zeta P.rho P.eta gZ g uZ u he he1 hn11
    have row := row4_le e (k.regions + k.priors + 3) (by omega)
    have := hk.liftTr
    exact ((sc _).times tw).le (by omega)
  · -- squeeze
    have sw := sqWeight_bounded c k.layout k.squeeze P.squeeze P.rho gS g uS u (by omega)
    have row := row5_le e (k.regions + k.priors + 4) (by omega)
    have := hk.liftSq
    exact ((sc _).times sw).le (by omega)

/-- **A key's correction stays one below the table**, the batching factor
    `b` of `Maps::at` taking the remaining degree. -/
theorem key_correction (c : Consts E) (k : Key) (e : Envelope) (P : Point (Co ι)) (hP : P.Ok)
    (hk : k.Fits e P.rho.length) :
    Bounded (tableMax e - 1) (fun x => k.correction c (P.at x)) := by
  obtain ⟨⟨gO, uO⟩, -, -, -, -, ⟨hgw, hgw1⟩, ⟨hgb, hgb1⟩, -, -, -, -, -, -, -, -, -,
    ⟨he, he1⟩, ⟨gA, uA⟩, ⟨gZ, uZ⟩, -⟩ := hP
  have hn := hk.n_le
  have hn11 := hk.n_ge
  have hN := hk.N_le
  have hP := hk.P_le
  have sc (j : Nat) : Bounded (popcount j) (fun x => scale (vals P.alpha x) j) :=
    (scale_bounded P.alpha gA j).le (scaleDeg_le uA j)
  simp only [Key.correction, KeyWeight.Point.at, WordRegion.rI, WordRegion.rLane, Region.rI,
    Region.rLane, ← vals_take, ← vals_drop]
  refine Bounded.add (Bounded.add ?_ ?_) ?_
  · refine sumMap_bounded _ _ fun ⟨r, m⟩ hm => ?_
    obtain ⟨hr, hml⟩ := mem_zipIdx hm
    have wc := wordConst_bounded r.region (P.outer.take 6) ((P.outer.drop 6).take r.rowVars)
      ((P.outer.drop (6 + r.rowVars)).take r.region.laneVars) P.gammaW
      (gO.take 6) ((gO.drop 6).take _) ((gO.drop _).take _) hgw
    have row := row0_le e (k.priors + m) (by simp [Key.regions] at hN; omega)
    have hout := hk.wordOuter r hr
    have := take_le uO 6
    have := take_le (uO.drop 6) r.rowVars
    have := take_le (uO.drop (6 + r.rowVars)) r.region.laneVars
    unfold WordRegion.outerVars at hout
    dsimp only
    exact ((sc _).times wc).le (by omega)
  · refine sumMap_bounded _ _ fun ⟨r, m⟩ hm => ?_
    obtain ⟨hr, hml⟩ := mem_zipIdx hm
    have ec := extConst_bounded c r (P.outer.take r.rowVars) ((P.outer.drop r.rowVars).take r.laneVars)
      P.gammaBe (gO.take _) ((gO.drop _).take _) hgb
    have row := row0_le e (k.priors + k.words.length + m) (by simp [Key.regions] at hN; omega)
    have hout := hk.extOuter r hr
    have := take_le uO r.rowVars
    have := take_le (uO.drop r.rowVars) r.laneVars
    unfold Region.outerVars at hout
    dsimp only
    exact ((sc _).times ec).le (by omega)
  · have tt := trTarget_bounded c k.transcript P.zeta P.eta gZ uZ he he1
    have row := row4_le e (k.regions + k.priors + 3) (by omega)
    have := hk.liftTr
    exact ((sc _).times tt).le (by omega)

/-- The weight and correction of a key at a point of the line's
    coordinates: the two maps `Maps::at` evaluates for each key. -/
def _root_.PanZk.Zkvm.KeyWeight.Key.maps (c : Consts E) (k : Key) (P : Point (Co ι)) : Maps ι :=
  ⟨fun x => k.weight c (P.at x), fun x => k.correction c (P.at x)⟩

/-- One key's weight along any line has degree at most the table's
    maximum, and its correction (no batching factor) one less. -/
def KeyDegree (e : Envelope) (m : Maps ι) : Prop :=
  Bounded (tableMax e) m.weight ∧ Bounded (tableMax e - 1) m.correction

/-- **The degree of one key.** Every key inside the envelope, at every
    point whose coordinates have degree at most one, meets `KeyDegree`. -/
theorem key_degree (c : Consts E) (k : Key) (e : Envelope) (P : Point (Co ι)) (hP : P.Ok)
    (hk : k.Fits e P.rho.length) (hR : P.tauR.length + P.tauL.length + P.tauP.length ≤ e.R) :
    KeyDegree e (k.maps c P) :=
  ⟨key_weight c k e P hP hk hR, key_correction c k e P hP hk⟩

#assert_std_axioms key_degree

end PanZk.Zkvm.KeyWeightDegree
