import Coordination.DenominationsModel

/-!
# A lower bound from a chain of requests

Put the two distinguished recipients first. All remaining requests are
zero or one, so the first two recipients account for the entire difference
between total amount and total part count. Each comparison holds one of
these two amounts fixed.
-/

namespace Coordination.Denominations.Minimax

private theorem endpoints {ds x i : List Nat} (path : Route ds x i)
    (pos : Counts.positive ds) (a b c : Nat) (zs : List Nat)
    (shape : x = a :: b :: c :: zs) (tiny : ∀ z ∈ zs, z ≤ 1) :
    i.count 0 + i.count 1 + i.count 2 + zs.sum = ds.length ∧
    (a ≤ 1 → i.count 0 = a) ∧ (b ≤ 1 → i.count 1 = b) ∧ (c ≤ 1 → i.count 2 = c) := by
  induction path generalizing a b c zs with
  | done _ zero =>
    rw [shape, List.sum_cons, List.sum_cons, List.sum_cons] at zero
    simp only [List.count_nil, List.length_nil]
    omega
  | @give d left y right parts path _ ih =>
    have hd := pos d (by simp)
    have hp : Counts.positive parts := fun z hz => pos z (by simp [hz])
    match left with
    | [] =>
      match right with
      | [] | [_] => simp at shape
      | u :: v :: us =>
        simp only [List.nil_append, List.cons.injEq] at shape
        obtain ⟨rfl,rfl,rfl,rfl⟩ := shape
        have := ih hp y u v us rfl tiny
        simp
        omega
    | [w] =>
      match right with
      | [] => simp at shape
      | u :: us =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at shape
        obtain ⟨rfl,rfl,rfl,rfl⟩ := shape
        have := ih hp w y u us rfl tiny
        simp
        omega
    | [w,u] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at shape
      obtain ⟨rfl,rfl,rfl,rfl⟩ := shape
      have := ih hp w u y right rfl tiny
      simp
      omega
    | w :: u :: v :: ws =>
      simp only [List.cons_append, List.cons.injEq] at shape
      obtain ⟨rfl,rfl,rfl,rfl⟩ := shape
      have hh := tiny (d+y) (by simp)
      have ht : ∀ z ∈ ws ++ y :: right, z ≤ 1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact tiny z (List.mem_append_left _ hz)
        rcases List.mem_cons.mp hz with rfl|hz
        · omega
        exact tiny z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      have hi := ih hp w u v (ws ++ y :: right) rfl ht
      simp only [List.sum_append, List.sum_cons] at hi
      simp
      omega

variable {ds : List Nat} {r N δ : Nat} (p : Law ds r N)

private theorem expectedThree (pos : Counts.positive ds) (a b c : Nat) (zs : List Nat)
    (len : (a :: b :: c :: zs).length = r) (sum : (a :: b :: c :: zs).sum = ds.sum)
    (tiny : ∀ z ∈ zs, z ≤ 1) :
    let paths := p.choices (a :: b :: c :: zs)
    Counts.count 0 paths + Counts.count 1 paths + Counts.count 2 paths + N * zs.sum = N * ds.length ∧
    (a ≤ 1 → Counts.count 0 paths = N * a) ∧
    (b ≤ 1 → Counts.count 1 paths = N * b) ∧
    (c ≤ 1 → Counts.count 2 paths = N * c) := by
  dsimp only
  have valid := p.valid _ len sum
  simp only [← p.size _ len sum]
  generalize p.choices (a :: b :: c :: zs) = paths at *
  induction paths with
  | nil => simp [Counts.count]
  | cons i is ih =>
    have one := endpoints (valid i (by simp)) pos a b c zs rfl tiny
    have rest := ih (fun j hj => valid j (by simp [hj]))
    simp only [Counts.count, List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul] at *
    omega

private theorem expected (pos : Counts.positive ds) (hr : 3 ≤ r) (a b : Nat) (zs : List Nat)
    (len : (a :: b :: zs).length = r) (sum : (a :: b :: zs).sum = ds.sum)
    (tiny : ∀ z ∈ zs, z ≤ 1) :
    let paths := p.choices (a :: b :: zs)
    Counts.count 0 paths + Counts.count 1 paths + N * zs.sum = N * ds.length ∧
    (a ≤ 1 → Counts.count 0 paths = N * a) ∧
    (b ≤ 1 → Counts.count 1 paths = N * b) := by
  cases zs with
  | nil => simp at len; omega
  | cons c cs =>
    obtain ⟨tot,ha,hb,hc⟩ := expectedThree p pos a b c cs len sum
      (fun z hz => tiny z (by simp [hz]))
    refine ⟨?_,ha,hb⟩
    rw [hc (tiny c (by simp))] at tot
    simpa only [List.sum_cons, Nat.mul_add, Nat.add_assoc] using tot

/-- At a vertex s = 0. On the way to the next vertex the first
recipient gets s of the singletons while the second amount stays fixed. -/
private def request (B r t s : Nat) : List Nat :=
  (1+t+s) :: (1+(B-r-t)) :: (List.replicate (r-2-s) 1 ++ List.replicate s 0)

private theorem onChain (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    {t s : Nat} (ht : t ≤ ds.sum - r) (hs : s ≤ r-2) :
    let x := request ds.sum r t s
    let paths := p.choices x
    x.length = r ∧ x.sum = ds.sum ∧
    Counts.count 0 paths + Counts.count 1 paths + N * (r-2-s) = N * ds.length ∧
    (1+t+s ≤ 1 → Counts.count 0 paths = N * (1+t+s)) ∧
    (1+(ds.sum-r-t) ≤ 1 → Counts.count 1 paths = N * (1+(ds.sum-r-t))) := by
  have len : (request ds.sum r t s).length = r := by simp [request]; omega
  have sum : (request ds.sum r t s).sum = ds.sum := by
    simp [request, List.sum_replicate_nat]
    omega
  refine ⟨len,sum,?_⟩
  have z := expected p pos hr (1+t+s) (1+(ds.sum-r-t))
    (List.replicate (r-2-s) 1 ++ List.replicate s 0) len sum (by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz <;>
        have := (List.mem_replicate.mp hz).2 <;> omega)
  simpa only [request, List.sum_append, List.sum_replicate_nat,
    Nat.mul_one, Nat.mul_zero, Nat.add_zero] using z

private def first (t : Nat) :=
  Counts.count 0 (p.choices (request ds.sum r t 0))

/-- Moving s units from the second recipient to the first via the
singletons costs at most two comparisons, even for a shortened step. -/
private theorem step (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) {t s : Nat} (ht : t+s ≤ ds.sum-r) (hs : s ≤ r-2) :
    first p t + N*s ≤ first p (t+s) + 2*δ := by
  have a := onChain p pos hr hB (t := t) (s := 0) (by omega) (by omega)
  have b := onChain p pos hr hB (t := t) (by omega) hs
  have c := onChain p pos hr hB ht (s := 0) (by omega)
  have second := h _ _ b.1 b.2.1 a.1 a.2.1 1 (by omega) rfl
  have fst := h _ _ b.1 b.2.1 c.1 c.2.1 0 (by omega) (by
    change 1+t+s = 1+(t+s)
    exact Nat.add_assoc ..)
  have ta := a.2.2.1
  have tb := b.2.2.1
  clear a b c
  rw [Nat.sub_zero] at ta
  rw [Nat.mul_sub] at tb
  have := Nat.mul_le_mul_left N hs
  unfold first
  omega

private theorem walk (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) (q t : Nat) (reach : t ≤ q * (r-2)) (ht : t ≤ ds.sum-r) :
    first p 0 + N*t ≤ first p t + 2*q*δ := by
  induction q generalizing t with
  | zero =>
    have : t = 0 := by simpa using reach
    simp [this]
  | succ q ih =>
    rw [Nat.succ_mul] at reach
    let a := min t (q*(r-2))
    have ha : a ≤ t := Nat.min_le_left _ _
    have prev := ih a (Nat.min_le_right _ _) (by omega)
    have next := step p pos hr hB h (t := a) (s := t-a) (by omega) (by unfold a; omega)
    rw [Nat.add_sub_of_le ha, Nat.mul_sub] at next
    have := Nat.mul_le_mul_left N ha
    rw [Nat.mul_succ, Nat.add_mul]
    omega

/-- Any number of steps covering the interval gives a bound. -/
private theorem chain (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) (q : Nat) (reach : ds.sum-r ≤ q * (r-2)) :
    N * (ds.sum - ds.length) ≤ 2*q*δ := by
  have cost := walk p pos hr hB h q _ reach (Nat.le_refl _)
  have start := onChain p pos hr hB (t := 0) (s := 0) (by omega) (by omega)
  have stop := onChain p pos hr hB (Nat.le_refl _) (s := 0) (by omega)
  have left := start.2.2.2.1 (by omega)
  have right := stop.2.2.2.2 (by omega)
  have total := stop.2.2.1
  clear start stop
  rw [Nat.sub_zero] at total
  have split := congrArg (N * ·) (show ds.sum = ds.sum-r + (r-2) + 2 by omega)
  rw [Nat.mul_add, Nat.mul_add] at split
  unfold first at cost
  simp only [Nat.sub_self, Nat.add_zero, Nat.mul_one] at left right
  rw [Nat.mul_sub]
  omega

/-- Every routing law incurs at least d divided by twice the number of
steps, with the ceiling expressed using natural division. -/
theorem lower_short (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) :
    N * (ds.sum - ds.length) ≤ 2 * ((ds.sum - r + (r - 2) - 1) / (r - 2)) * δ := by
  apply chain p pos hr hB h
  have := Nat.lt_div_mul_add (a := ds.sum-r+(r-2)-1) (show 0 < r-2 by omega)
  omega

private theorem multiple (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) {u : Nat} (hu : ds.sum-r ≤ u) (hd : r-2 ∣ u) :
    N * (ds.sum - ds.length) * (r-2) ≤ 2 * u * δ := by
  have seq := chain p pos hr hB h (u / (r-2)) (by rwa [Nat.div_mul_cancel hd])
  apply Nat.le_trans (Nat.mul_le_mul_right (r-2) seq)
  rw [Nat.mul_right_comm _ δ, Nat.mul_assoc 2, Nat.div_mul_cancel hd]
  exact Nat.le_refl _

/-- If r−2 divides B−2 all steps have full size. -/
theorem lower_divisible (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) (hd : r - 2 ∣ ds.sum - 2) :
    N * (ds.sum - ds.length) * (r - 2) ≤ 2 * (ds.sum - r) * δ := by
  apply multiple p pos hr hB h (Nat.le_refl _)
  rw [show ds.sum-r = ds.sum-2-(r-2) by omega]
  exact Nat.dvd_sub hd (Nat.dvd_refl _)

/-- A multiple one unit beyond the endpoint also gives a bound.
Only the matching construction uses parity. -/
theorem lower_succ (pos : Counts.positive ds) (hr : 3 ≤ r) (hB : r < ds.sum)
    (h : Budget p δ) (hd : r - 2 ∣ ds.sum - r + 1) :
    N * (ds.sum - ds.length) * (r - 2) ≤ 2 * (ds.sum - r + 1) * δ :=
  multiple p pos hr hB h (by omega) hd

/-- At nine units and five recipients one can charge two twos against
the same five. The resulting inequality improves the chain bound d/4. -/
theorem lower_nine (p : Law ds 5 N) (pos : Counts.positive ds) (hB : ds.sum = 9)
    (h : Budget p δ) :
    2 * (N * (ds.sum - ds.length)) ≤ 7 * δ := by
  have a := expectedThree p pos 1 1 5 [1,1] rfl hB.symm (by decide)
  have b := expectedThree p pos 4 0 5 [0,0] rfl hB.symm (by decide)
  have c := expectedThree p pos 0 4 5 [0,0] rfl hB.symm (by decide)
  have d := expectedThree p pos 4 2 1 [1,1] rfl hB.symm (by decide)
  have e := expectedThree p pos 2 4 1 [1,1] rfl hB.symm (by decide)
  have f := (expectedThree p pos 2 2 5 [0,0] rfl hB.symm (by decide)).1
  simp [Nat.mul_two] at a b c d e f
  -- Five saves everything at the first request. Each four therefore
  -- saves at most one budget beside a five, or two beside a two.
  have ba := h [4,0,5,0,0] [1,1,5,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  have ca := h [0,4,5,0,0] [1,1,5,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  have bd := h [4,0,5,0,0] [4,2,1,1,1] rfl hB.symm rfl hB.symm 0 (by decide) rfl
  have ce := h [0,4,5,0,0] [2,4,1,1,1] rfl hB.symm rfl hB.symm 1 (by decide) rfl
  -- At (2,2,5,0,0) each two saves at least d minus three budgets.
  have fd := h [2,2,5,0,0] [4,2,1,1,1] rfl hB.symm rfl hB.symm 1 (by decide) rfl
  have fe := h [2,2,5,0,0] [2,4,1,1,1] rfl hB.symm rfl hB.symm 0 (by decide) rfl
  have fa := h [2,2,5,0,0] [1,1,5,1,1] rfl hB.symm rfl hB.symm 2 (by decide) rfl
  rw [hB,Nat.mul_sub]
  omega


private theorem count_min {x i : List Nat} (route : Route ds x i)
    (small : ∀ a ∈ ds, a ≤ 2) (j : Nat) : x[j]?.getD 0 ≤ 2 * i.count j := by
  rw [← Counts.amount_eq j route]
  induction route with
  | done => simp [Counts.amount]
  | give a l y b _ ih =>
    have ha := small a (by simp)
    specialize ih (fun v hv => small v (by simp [hv]))
    simp only [Counts.amount, List.count_cons, beq_iff_eq]
    split <;> omega

/-- With maximum part two and just r−1 units, the first link of the
chain already forces a half-part gap. -/
theorem boundary_lower (pos : Counts.positive ds) (small : ∀ a ∈ ds, a ≤ 2)
    (hr : 3 ≤ r) (hB : r < ds.sum) (edge : ds.sum + r = 2*ds.length+1)
    (h : Budget p δ) : N ≤ 2*δ := by
  obtain ⟨lx,sx,cx,start,_⟩ := onChain p pos hr hB (t := 0) (s := 0) (by omega) (by omega)
  obtain ⟨ly,sy,cy,_,_⟩ := onChain p pos hr hB (t := 1) (s := 0) (by omega) (by omega)
  obtain ⟨lz,sz,cz,_,_⟩ := onChain p pos hr hB (t := 0) (s := 1) (by omega) (by omega)
  have a := h _ _ lz sz ly sy 0 (by omega) rfl
  have b := h _ _ lz sz lx sx 1 (by omega) rfl
  specialize start (by omega)
  have cap : N * (ds.length - (r-1)) ≤ Counts.count 1 (p.choices (request ds.sum r 1 0)) := by
    have valid := p.valid _ ly sy
    conv => lhs; rw [← p.size _ ly sy]
    generalize p.choices (request ds.sum r 1 0) = paths at valid ⊢
    induction paths with
    | nil => simp
    | cons i is ih =>
      have c := count_min (valid i (by simp)) small 1
      simp [request] at c
      specialize ih (fun v hv => valid v (by simp [hv]))
      simp only [Counts.count, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
      omega
  have le := Nat.mul_le_mul_left N (show r ≤ ds.length by omega)
  have low := Nat.mul_le_mul_left N hr
  rw [Nat.mul_succ, Nat.mul_two] at low
  simp only [Nat.mul_one, Nat.sub_zero, Nat.mul_sub, Nat.mul_two] at cap cx cy cz start
  omega

end Coordination.Denominations.Minimax
