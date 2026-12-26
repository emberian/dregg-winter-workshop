import Coordination.DenominationsRule
import Coordination.DenominationsMinimax

/-! # Minimax variation over all probability laws

The lower bounds for rules with weights in any ordered field, and the optima
that they give together with the rational constructions. -/
namespace Coordination.Denominations.Minimax
open OrderedField
open Counts (units_min units_of_small)

variable {F : Type u} [OrderedField F] {ds : List Nat} {r : Nat} {ε : F}

namespace Rule

private theorem three (p : Rule F ds r) (pos : Counts.positive ds) (a b c : Nat) (zs : List Nat)
    (len : (a :: b :: c :: zs).length = r) (bal : (a :: b :: c :: zs).sum = ds.sum)
    (tiny : ∀ z ∈ zs, z ≤ 1) :
    let x := a :: b :: c :: zs
    p.mean x 0 + p.mean x 1 + p.mean x 2 + (zs.sum : F) = ds.length ∧
    (a ≤ 1 → p.mean x 0 = a) ∧ (b ≤ 1 → p.mean x 1 = b) ∧ (c ≤ 1 → p.mean x 2 = c) := by
  have one := fun i (h : Route ds (a :: b :: c :: zs) i) => endpoints h pos a b c zs rfl tiny
  have fixed (j v : Nat) (h : ∀ i, Route ds (a :: b :: c :: zs) i → i.count j = v) :
      p.mean (a :: b :: c :: zs) j = v := by
    unfold mean
    rw [p.expect_congr len bal (g := fun _ => (v:F)) fun i hi => by rw [h i hi],
      p.expect_const len bal]
  refine ⟨?_, fun h => fixed 0 a fun i hi => (one i hi).2.1 h,
    fun h => fixed 1 b fun i hi => (one i hi).2.2.1 h, fun h => fixed 2 c fun i hi => (one i hi).2.2.2 h⟩
  have e := p.expect_congr len bal
    (f := fun i => (i.count 0 : F) + (i.count 1 : F) + (i.count 2 : F) + (zs.sum : F))
    (g := fun _ => (ds.length : F)) fun i hi => by
      rw [← cast_add, ← cast_add, ← cast_add, (one i hi).1]
  rwa [p.expect_const len bal, p.expect_add, p.expect_add, p.expect_add, p.expect_const len bal] at e

/-- The chain: at `s = 0` the middle amounts are ones. -/
private theorem onChain (p : Rule F ds r) (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    {t s : Nat} (ht : t ≤ ds.sum - r) (hs : s ≤ r-2) :
    let x := request ds.sum r t s
    x.length = r ∧ x.sum = ds.sum ∧
    p.mean x 0 + p.mean x 1 + ((r-2-s : Nat) : F) = ds.length ∧
    (1+t+s ≤ 1 → p.mean x 0 = 1) ∧ (1+(ds.sum-r-t) ≤ 1 → p.mean x 1 = 1) := by
  have len : (request ds.sum r t s).length = r := by simp [request]; omega
  have bal : (request ds.sum r t s).sum = ds.sum := by
    simp [request, List.sum_replicate_nat]; omega
  refine ⟨len,bal,?_⟩
  have tiny : ∀ z ∈ List.replicate (r-2-s) 1 ++ List.replicate s 0, z ≤ 1 := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz <;> have := (List.mem_replicate.mp hz).2 <;> omega
  have total : (List.replicate (r-2-s) 1 ++ List.replicate s 0).sum = r-2-s := by
    simp [List.sum_replicate_nat]
  rw [← total]
  have z (cs : List Nat) (e : List.replicate (r-2-s) 1 ++ List.replicate s 0 = cs)
      (ne : cs ≠ []) (tiny : ∀ z ∈ cs, z ≤ 1)
      (len : ((1+t+s) :: (1+(ds.sum-r-t)) :: cs).length = r)
      (bal : ((1+t+s) :: (1+(ds.sum-r-t)) :: cs).sum = ds.sum) :
      p.mean ((1+t+s) :: (1+(ds.sum-r-t)) :: cs) 0 + p.mean ((1+t+s) :: (1+(ds.sum-r-t)) :: cs) 1
        + (cs.sum : F) = ds.length ∧
      (1+t+s ≤ 1 → p.mean ((1+t+s) :: (1+(ds.sum-r-t)) :: cs) 0 = 1) ∧
      (1+(ds.sum-r-t) ≤ 1 → p.mean ((1+t+s) :: (1+(ds.sum-r-t)) :: cs) 1 = 1) := by
    cases cs with
    | nil => exact (ne rfl).elim
    | cons c cs =>
      obtain ⟨tot,h₀,h₁,h₂⟩ := p.three pos _ _ c cs len bal fun z hz => tiny z (by simp [hz])
      rw [h₂ (tiny c (by simp))] at tot
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · rw [List.sum_cons, cast_add]; grind
      · rw [h₀ h, show 1+t+s = 1 by omega, cast_one]
      · rw [h₁ h, show 1+(ds.sum-r-t) = 1 by omega, cast_one]
  apply z _ rfl _ tiny len bal
  intro h
  have := congrArg List.length h
  simp at this
  omega

private def first (p : Rule F ds r) (t : Nat) := p.mean (request ds.sum r t 0) 0

private theorem step {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : p.Variation ε) {t s : Nat} (ht : t+s ≤ ds.sum-r) (hs : s ≤ r-2) :
    p.first t + s ≤ p.first (t+s) + 2*ε := by
  have a := p.onChain pos hr hB (t := t) (s := 0) (by omega) (by omega)
  have b := p.onChain pos hr hB (t := t) (by omega) hs
  have c := p.onChain pos hr hB ht (s := 0) (by omega)
  have second := h _ _ b.1 b.2.1 a.1 a.2.1 1 (by omega) rfl
  have fst := h _ _ b.1 b.2.1 c.1 c.2.1 0 (by omega) (by
    change 1+t+s = 1+(t+s)
    exact Nat.add_assoc ..)
  have ta := a.2.2.1
  have tb := b.2.2.1
  rw [Nat.sub_zero] at ta
  rw [cast_sub hs] at tb
  unfold first
  grind

private theorem walk {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : p.Variation ε) (t q k : Nat) (reach : k ≤ q * (r-2)) (hk : t+k ≤ ds.sum-r) :
    p.first t + k ≤ p.first (t+k) + 2*q*ε := by
  induction q generalizing k with
  | zero =>
    have : k = 0 := by simpa using reach
    subst this
    rw [cast_zero, Nat.add_zero]
    grind
  | succ q ih =>
    rw [Nat.succ_mul] at reach
    obtain ⟨a,s,rfl,ha,hs⟩ : ∃ a s, k = a+s ∧ a ≤ q*(r-2) ∧ s ≤ r-2 :=
      ⟨min k (q*(r-2)), k - min k (q*(r-2)), by omega, by omega, by omega⟩
    have prev := ih a ha (by omega)
    have next := step pos hr hB h (t := t+a) (s := s) (by omega) hs
    rw [Nat.add_assoc] at next
    rw [cast_add, cast_succ]
    grind

/-- The part of the chain from the first amount `1+t` to its end, in at most `q` steps. -/
private theorem rise {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : p.Variation ε) (t q : Nat) (ht : t ≤ ds.sum-r) (reach : ds.sum-r-t ≤ q * (r-2)) :
    p.first t + ((ds.sum - 1 - t : Nat) : F) ≤ ds.length + 2*q*ε := by
  have w := walk pos hr hB h t q _ reach (by omega)
  rw [Nat.add_sub_of_le ht] at w
  have stop := p.onChain pos hr hB (Nat.le_refl _) (s := 0) (by omega)
  have total := stop.2.2.1
  rw [stop.2.2.2.2 (by omega), Nat.sub_zero] at total
  unfold first at *
  rw [show ds.sum-1-t = (ds.sum-r-t) + (r-2) + 1 by omega, cast_succ, cast_add]
  grind

private theorem chain {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : p.Variation ε) (q : Nat) (reach : ds.sum-r ≤ q * (r-2)) :
    ((ds.sum - ds.length : Nat) : F) ≤ 2*q*ε := by
  have e := rise pos hr hB h 0 q (by omega) (by omega)
  have start := p.onChain pos hr hB (t := 0) (s := 0) (by omega) (by omega)
  unfold first at e
  rw [start.2.2.2.1 (by omega)] at e
  have le := units_min pos
  rw [cast_sub le]
  rw [show ds.sum - 1 - 0 = ds.sum - 1 by omega, cast_sub (by omega), cast_one] at e
  grind

/-- Result 1: every rule has variation at least `d/(2n)`, where `n` is the quotient of
`B-r` by `r-2` rounded up. -/
theorem lower_short {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : p.Variation ε) :
    ((ds.sum - ds.length : Nat) : F) / (2 * ((ds.sum - r + (r - 2) - 1) / (r - 2)) : Nat) ≤ ε := by
  have reach := Nat.lt_div_mul_add (a := ds.sum-r+(r-2)-1) (show 0 < r-2 by omega)
  have c := chain pos hr hB h ((ds.sum - r + (r - 2) - 1) / (r - 2)) (by omega)
  rw [div_le, cast_mul]
  · exact c
  · apply cast_pos.mpr
    have := Nat.div_pos (show r-2 ≤ ds.sum-r+(r-2)-1 by omega) (by omega)
    omega

private theorem multiple {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r)
    (hB : r < ds.sum) (h : p.Variation ε) {u : Nat} (hu : ds.sum-r ≤ u) (hd : r-2 ∣ u) :
    (((ds.sum - ds.length) * (r-2) : Nat) : F) / (2*u : Nat) ≤ ε := by
  obtain ⟨q,rfl⟩ := hd
  have c := chain pos hr hB h q (by rwa [Nat.mul_comm])
  have pr := cast_nonneg (F := F) (r-2)
  have := mul_le c pr
  rw [div_le (cast_pos.mpr (by omega)), cast_mul, cast_mul, cast_mul]
  grind

/-- All steps have full size. -/
theorem lower_divisible {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r)
    (hB : r < ds.sum) (h : p.Variation ε) (hd : r - 2 ∣ ds.sum - 2) :
    (((ds.sum - ds.length) * (r-2) : Nat) : F) / (2*(ds.sum-r) : Nat) ≤ ε := by
  apply multiple pos hr hB h (Nat.le_refl _)
  rw [show ds.sum-r = ds.sum-2-(r-2) by omega]
  exact Nat.dvd_sub hd (Nat.dvd_refl _)

theorem lower_succ {p : Rule F ds r} (pos : Counts.positive ds) (hr : 3 ≤ r)
    (hB : r < ds.sum) (h : p.Variation ε) (hd : r - 2 ∣ ds.sum - r + 1) :
    (((ds.sum - ds.length) * (r-2) : Nat) : F) / (2*(ds.sum-r+1) : Nat) ≤ ε :=
  multiple pos hr hB h (by omega) hd

/-- No variation at all is possible exactly when every part is one. -/
theorem zero_iff (p : Rule F ds r) (pos : Counts.positive ds) (hr : 3 ≤ r) :
    p.Variation 0 ↔ ∀ a ∈ ds, a = 1 := by
  constructor
  · intro h
    by_cases hB : r < ds.sum
    · have c := chain pos hr hB h (ds.sum-r) (Nat.le_mul_of_pos_right _ (by omega))
      have z : ((ds.sum - ds.length : Nat) : F) ≤ (0:Nat) := by rw [cast_zero]; grind
      exact units_of_small pos (by have := cast_le.mp z; omega)
    · -- A vector of zeros and ones is paid by units only.
      let x := List.replicate ds.sum 1 ++ List.replicate (r-ds.sum) 0
      have hx : x.length = r := by simp [x]; omega
      have sx : x.sum = ds.sum := by simp [x, List.sum_replicate_nat]
      obtain ⟨i,hi⟩ := p.exists_route hx sx
      have fits : ∀ {ds x i : List Nat}, Route ds x i → (∀ v ∈ x, v ≤ 1) → ∀ a ∈ ds, a ≤ 1 := by
        intro ds x i h
        induction h with
        | done => simp
        | give d a x b _ ih =>
          intro hv e he
          have hd := hv (d+x) (by simp)
          rcases List.mem_cons.mp he with rfl | he
          · omega
          · refine ih (fun v hm => ?_) e he
            rcases List.mem_append.mp hm with hm | hm
            · exact hv v (by simp [hm])
            · rcases List.mem_cons.mp hm with rfl | hm
              · omega
              · exact hv v (by simp [hm])
      intro a ha
      have := pos a ha
      have := fits hi (by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv <;>
          have := (List.mem_replicate.mp hv).2 <;> omega) a ha
      omega
  · intro ones x y hx sx hy sy j _ e
    have total (x : List Nat) (hx : x.length = r) (sx : x.sum = ds.sum) :
        p.mean x j = (x[j]?.getD 0 : Nat) := by
      unfold mean
      rw [p.expect_congr hx sx (g := fun _ => ((x[j]?.getD 0 : Nat) : F))
        fun i hi => by rw [Counts.all_ones hi ones j], p.expect_const hx sx]
    rw [total x hx sx, total y hy sy, e]
    grind

/-- Five recipients and nine units: two twos are charged against the same five. -/
theorem lower_nine {p : Rule F ds 5} (pos : Counts.positive ds) (hB : ds.sum = 9)
    (h : p.Variation ε) : ((4 * (ds.sum - ds.length) : Nat) : F) / (14 : Nat) ≤ ε := by
  have a := p.three pos 1 1 5 [1,1] rfl hB.symm (by decide)
  have b := p.three pos 4 0 5 [0,0] rfl hB.symm (by decide)
  have c := p.three pos 0 4 5 [0,0] rfl hB.symm (by decide)
  have d := p.three pos 4 2 1 [1,1] rfl hB.symm (by decide)
  have e := p.three pos 2 4 1 [1,1] rfl hB.symm (by decide)
  have f := (p.three pos 2 2 5 [0,0] rfl hB.symm (by decide)).1
  have ba := h [4,0,5,0,0] [1,1,5,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  have ca := h [0,4,5,0,0] [1,1,5,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  have bd := h [4,0,5,0,0] [4,2,1,1,1] rfl hB.symm rfl hB.symm 0 (by decide) rfl
  have ce := h [0,4,5,0,0] [2,4,1,1,1] rfl hB.symm rfl hB.symm 1 (by decide) rfl
  have fd := h [2,2,5,0,0] [4,2,1,1,1] rfl hB.symm rfl hB.symm 1 (by decide) rfl
  have fe := h [2,2,5,0,0] [2,4,1,1,1] rfl hB.symm rfl hB.symm 0 (by decide) rfl
  have fa := h [2,2,5,0,0] [1,1,5,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  have le := units_min pos
  have a₀ := a.2.1 (by decide)
  have a₁ := a.2.2.1 (by decide)
  have b₁ := b.2.2.1 (by decide)
  have c₀ := c.2.1 (by decide)
  have d₂ := d.2.2.2 (by decide)
  have e₂ := e.2.2.2 (by decide)
  have a := a.1
  have b := b.1
  have c := c.1
  have d := d.1
  have e := e.1
  rw [div_le (cast_pos.mpr (by decide)), cast_mul, cast_sub le, hB]
  simp only [List.sum_cons, List.sum_nil, Nat.reduceAdd, ← Lean.Grind.Semiring.ofNat_eq_natCast] at *
  grind

/-- Five recipients and six units: the single two is claimed by three recipients. -/
theorem lower_six {p : Rule F ds 5} (pos : Counts.positive ds) (hB : ds.sum = 6)
    (hd : ds.length = 5) (h : p.Variation ε) : (2 : F) / 3 ≤ ε := by
  have a := (p.three pos 2 2 2 [0,0] rfl hB.symm (by decide)).1
  have b := p.three pos 2 1 1 [1,1] rfl hB.symm (by decide)
  have c := p.three pos 1 2 1 [1,1] rfl hB.symm (by decide)
  have d := p.three pos 1 1 2 [1,1] rfl hB.symm (by decide)
  have ab := h [2,2,2,0,0] [2,1,1,1,1] rfl hB.symm rfl hB.symm 0 (by decide) rfl
  have ac := h [2,2,2,0,0] [1,2,1,1,1] rfl hB.symm rfl hB.symm 1 (by decide) rfl
  have ad := h [2,2,2,0,0] [1,1,2,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  have b₁ := b.2.2.1 (by decide)
  have b₂ := b.2.2.2 (by decide)
  have c₀ := c.2.1 (by decide)
  have c₂ := c.2.2.2 (by decide)
  have d₀ := d.2.1 (by decide)
  have d₁ := d.2.2.1 (by decide)
  have b := b.1
  have c := c.1
  have d := d.1
  rw [div_le (show (0:F) < 3 by grind)]
  simp only [hd, List.sum_cons, List.sum_nil, Nat.reduceAdd, ← Lean.Grind.Semiring.ofNat_eq_natCast] at *
  grind

/-- Parts of size at most two with just `r-1` units have variation at least one half. -/
theorem boundary_lower {p : Rule F ds r} (pos : Counts.positive ds) (small : ∀ a ∈ ds, a ≤ 2)
    (hr : 3 ≤ r) (hB : r < ds.sum) (edge : ds.sum + r = 2*ds.length+1) (h : p.Variation ε) :
    (1 : F) / 2 ≤ ε := by
  obtain ⟨lx,sx,cx,start,_⟩ := p.onChain pos hr hB (t := 0) (s := 0) (by omega) (by omega)
  obtain ⟨ly,sy,cy,_,_⟩ := p.onChain pos hr hB (t := 1) (s := 0) (by omega) (by omega)
  obtain ⟨lz,sz,cz,_,_⟩ := p.onChain pos hr hB (t := 0) (s := 1) (by omega) (by omega)
  have a := h _ _ lz sz ly sy 0 (by omega) rfl
  have b := h _ _ lz sz lx sx 1 (by omega) rfl
  specialize start (by omega)
  have cap := p.expect_le ly sy (f := fun _ => ((ds.length - (r-1) : Nat) : F))
    (g := fun i => (i.count 1 : F)) fun i hi => cast_le.mpr (by
      have c := count_min hi small 1
      simp [request] at c
      omega)
  rw [p.expect_const ly sy, cast_sub (by omega), cast_sub (by omega), cast_one] at cap
  rw [cast_sub (by omega), cast_sub (by omega)] at cz
  rw [cast_sub (by omega), cast_sub (by omega)] at cx cy
  simp only [cast_zero, cast_one] at *
  unfold mean at *
  rw [div_le (show (0:F) < 2 by grind)]
  have two : ((2:Nat):F) = 2 := rfl
  rw [two] at cx cy cz
  grind

/-- On three recipients with amounts `(3,1,B-4)` or `(2,1,B-3)` near the start of a tight chain. -/
private theorem tight {ds : List Nat} {p : Rule F ds 3} (pos : Counts.positive ds)
    (t : Nat) (hB : 3 < ds.sum) (ht : t ≤ ds.sum-3)
    (h : p.Variation ε) :
    p.first t + ((ds.sum-1-t : Nat) : F) ≤ ds.length + 2*((ds.sum-3-t : Nat) : F)*ε :=
  rise pos (Nat.le_refl _) hB h t _ ht (by omega)

/-- A part is one of those given to a recipient who has a single part. -/
private theorem alone {x i : List Nat} (h : Route ds x i) (j v : Nat)
    (hx : x[j]?.getD 0 = v) (hv : 0 < v) (one : i.count j < 2) : v ∈ ds := by
  rw [← hx, ← Counts.amount_eq j h] at hv ⊢
  clear hx
  have none : ∀ (ds i : List Nat), i.count j = 0 → Counts.amount j ds i = 0 := by
    intro ds i h
    induction i generalizing ds with
    | nil => cases ds <;> rfl
    | cons k i ih =>
      cases ds with
      | nil => rfl
      | cons d ds =>
        simp only [List.count_cons, beq_iff_eq] at h
        split at h
        · omega
        · next ne => rw [Counts.amount, ih ds (by omega), ite_eq_right ne]
  clear h
  induction i generalizing ds with
  | nil => cases ds <;> simp [Counts.amount] at hv
  | cons k i ih =>
    cases ds with
    | nil => simp [Counts.amount] at hv
    | cons d ds =>
      simp only [List.count_cons, beq_iff_eq] at one
      rw [Counts.amount] at hv ⊢
      by_cases e : k = j
      · rw [ite_eq_left e] at hv one ⊢
        rw [none ds i (by omega)]
        simp
      · rw [ite_eq_right e, Nat.zero_add] at hv ⊢
        rw [ite_eq_right e] at one
        exact List.mem_cons_of_mem _ (ih hv (by omega))

/-- Result 6(d), first half: beyond `2d = B-3` a rule that attains `d/(2(B-3))` needs a part
of size three. -/
theorem three_needed {ds : List Nat} {p : Rule F ds 3} (pos : Counts.positive ds)
    (hB : 5 ≤ ds.sum) (hd : ds.sum - 3 < 2*(ds.sum - ds.length))
    (h : p.Variation (((ds.sum - ds.length : Nat) : F) / (2*(ds.sum-3) : Nat))) : 3 ∈ ds := by
  have e := tight pos 2 (by omega) (by omega) h
  have on := p.onChain pos (Nat.le_refl _) (by omega) (t := 2) (s := 0) (by omega) (by omega)
  have le := units_min pos
  have small : p.first 2 < (2 : Nat) := by
    have pB : (0:F) < ((ds.sum-3 : Nat) : F) := cast_pos.mpr (by omega)
    have lt : ((ds.sum-3 : Nat) : F) < ((2*(ds.sum - ds.length) : Nat) : F) := cast_lt.mpr hd
    have s₁ : ((ds.sum-3-2 : Nat) : F) = ((ds.sum-3 : Nat) : F) - (2:Nat) := cast_sub (by omega)
    have s₂ : ((ds.sum-1-2 : Nat) : F) = ((ds.sum-3 : Nat) : F) := by congr 1
    have s₃ : (ds.length : F) + ((ds.sum - ds.length : Nat) : F) = ((ds.sum-3 : Nat) : F) + (3:Nat) := by
      rw [← cast_add, ← cast_add]; congr 1; omega
    rw [s₁, s₂] at e
    rw [cast_mul] at lt e
    generalize ((ds.sum-3 : Nat) : F) = b at *
    generalize ((ds.sum - ds.length : Nat) : F) = d at *
    generalize p.first 2 = f at *
    have q : b * (d / ((2:Nat)*b)) * (2:Nat) = d := by
      have two : (0:F) < (2:Nat) := cast_pos.mpr (by decide)
      grind
    have two : ((2:Nat):F) = 2 := rfl
    have thr : ((3:Nat):F) = 3 := rfl
    rw [two] at *
    rw [thr] at *
    generalize hc : d / (2*b) = c at *
    have pos4 : 1 < 4 * c := by
      apply Classical.byContradiction
      intro no
      have := mul_le (show 4*c ≤ 1 by grind) (Std.le_of_lt pB)
      grind
    grind
  obtain ⟨i,hi,lt⟩ := p.exists_small on.1 on.2.1 small
  exact alone hi 0 3 rfl (by decide) lt

/-- Result 6(d), second half: with ten units and six parts only this multiset attains `2/7`. -/
theorem ten_unique {ds : List Nat} {p : Rule F ds 3} (pos : Counts.positive ds)
    (hB : ds.sum = 10) (hd : ds.length = 6) (h : p.Variation (2/7)) :
    ds.Perm [3,2,2,1,1,1] := by
  have h₃ : 3 ∈ ds := by
    apply three_needed (p := p) pos (by omega) (by omega)
    rw [hB, hd]
    have e : ((10-6 : Nat) : F) / ((2*(10-3) : Nat) : F) = 2/7 := by
      change (4:F)/14 = 2/7
      grind
    rwa [e]
  have h₂ : 2 ∈ ds := by
    have e := tight pos 1 (by omega) (by omega) h
    have on := p.onChain pos (Nat.le_refl _) (by omega) (t := 1) (s := 0) (by omega) (by omega)
    have small : p.first 1 < (2 : Nat) := by
      rw [hB, hd] at e
      change p.first 1 + (8:F) ≤ 6 + 2*6*(2/7) at e
      change p.first 1 < (2:F)
      grind
    obtain ⟨i,hi,lt⟩ := p.exists_small on.1 on.2.1 small
    exact alone hi 0 2 rfl (by decide) lt
  -- Four positive parts with sum five remain.
  have e₃ := List.perm_cons_erase h₃
  have m₂ : 2 ∈ ds.erase 3 := (List.mem_erase_of_ne (by decide)).mpr h₂
  have e₂ := List.perm_cons_erase m₂
  have all := e₃.trans (e₂.cons 3)
  generalize (ds.erase 3).erase 2 = u at all
  have len := all.length_eq
  have tot := all.sum_nat
  have posu : ∀ a ∈ u, 0 < a := fun a ha => pos a (all.mem_iff.mpr (by simp [ha]))
  refine all.trans ?_
  rcases u with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp [hd] at len
  simp only [List.sum_cons, List.sum_nil, hB] at tot
  have pa := posu a (by simp)
  have pb := posu b (by simp)
  have pc := posu c (by simp)
  have pd := posu d (by simp)
  have : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∨ a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 1 ∨
      a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 1 ∨ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2 := by omega
  rcases this with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    decide

end Rule

end Coordination.Denominations.Minimax
