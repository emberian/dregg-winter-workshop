
/-!
# `Dsig.Crypto.BitzMaskedRound`

The masked integer round of `crates/dsig-ring-switch/src/bitz_bridge.rs` and its simulator.

The prover holds integers `mu` (the column sums of its bits under the public weights `U1`). The
statement fixes, for every correction row `c`, the residue `v c = (Σ_i M c i * mu i) % p`. The
prover draws masks `b i < 2^kb` and `e c < 2^ke` and publishes

* `hat i = mu i + b i`,
* `R c = Σ_i M c i * b i + p * e c`.

`realView` is that message. `simView` builds a message from the statement alone, out of the same
number of uniform integers. `masked_round_statistical_distance` bounds, for every test `D` on
messages, the difference between the number of mask choices on which `D` accepts the real message
and the number of simulator coins on which `D` accepts the simulated one: if every `mu i` and every
quotient `(Σ_i M c i * mu i) / p` is at most `2^-s` of its mask range, the difference is at most
`(n + m) / 2^s` of the coin space (`n` masks `b`, `m` masks `e`). That is the statistical distance
of the two messages.

`bitz_masked_round_distance` instantiates the hypotheses for the shape the Rust code uses
(`kb = 61 + l1 + s`, `ke = 64 + l1 + l2 + s`, `mu i < p * 2^l1`, weights below `p < 2^61`,
`n = 5 * 2^l2`).

Falsifiers: `falsifier_unmasked_round_separates` (with no masks, two witnesses of one statement have
different messages) and `falsifier_short_mask_separates` (a mask range no larger than `mu` gives a
test that always accepts the simulator and never the prover).

This file is about the integers `hat` and `R` only. The rest of the bridge's transcript (the
grand-product GKR, the leaf sumchecks, the binary commitment openings) is not modelled here.
-/

namespace Dsig.Crypto.BitzMaskedRound

set_option autoImplicit false

/-! ## Sums over ranges and over tuples -/

/-- `Σ_{x < K} f x`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K + 1, f => sumTo K f + f K

theorem sumTo_le_sumTo {K : Nat} {f g : Nat → Nat} (h : ∀ x, x < K → f x ≤ g x) :
    sumTo K f ≤ sumTo K g := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    exact Nat.add_le_add (ih fun x hx => h x (Nat.lt_succ_of_lt hx)) (h K (Nat.lt_succ_self K))

theorem sumTo_congr {K : Nat} {f g : Nat → Nat} (h : ∀ x, x < K → f x = g x) :
    sumTo K f = sumTo K g :=
  Nat.le_antisymm (sumTo_le_sumTo fun x hx => Nat.le_of_eq (h x hx))
    (sumTo_le_sumTo fun x hx => Nat.le_of_eq (h x hx).symm)

theorem sumTo_add (K : Nat) (f g : Nat → Nat) :
    sumTo K (fun x => f x + g x) = sumTo K f + sumTo K g := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [sumTo, ih]; omega

theorem sumTo_const (K c : Nat) : sumTo K (fun _ => c) = K * c := by
  induction K with
  | zero => simp [sumTo]
  | succ K ih => simp only [sumTo, ih, Nat.succ_mul]

theorem sumTo_le_const {K F : Nat} {f : Nat → Nat} (h : ∀ x, x < K → f x ≤ F) :
    sumTo K f ≤ K * F := by
  rw [← sumTo_const]; exact sumTo_le_sumTo h

/-- Product of the radices. -/
def prod : List Nat → Nat
  | [] => 1
  | K :: Ks => K * prod Ks

/-- `Σ f t` over the tuples `t` with `t[i] = x_i + s_i`, `x_i < K_i`, for radices and shifts
`(K_i, s_i)`. -/
def wsumShift : List (Nat × Int) → (List Int → Nat) → Nat
  | [], f => f []
  | (K, s) :: Ks, f => sumTo K fun x => wsumShift Ks fun t => f ((((x : Nat) : Int) + s) :: t)

/-- `Σ f t` over the tuples `t` with `0 ≤ t[i] < K_i`. -/
def wsum (Ks : List Nat) (f : List Int → Nat) : Nat := wsumShift (Ks.map fun K => (K, 0)) f

theorem wsum_nil (f : List Int → Nat) : wsum [] f = f [] := rfl

theorem wsum_cons (K : Nat) (Ks : List Nat) (f : List Int → Nat) :
    wsum (K :: Ks) f = sumTo K fun x => wsum Ks fun t => f (((x : Nat) : Int) :: t) := by
  simp only [wsum, List.map_cons, wsumShift, Int.add_zero]

theorem wsumShift_le_wsumShift : ∀ (Ks : List (Nat × Int)) {f g : List Int → Nat},
    (∀ t, t.length = Ks.length → f t ≤ g t) → wsumShift Ks f ≤ wsumShift Ks g
  | [], _, _, h => h [] rfl
  | (K, s) :: Ks, _, _, h =>
    sumTo_le_sumTo fun x _ => wsumShift_le_wsumShift Ks fun t ht => h _ (by simp [ht])

theorem wsumShift_congr (Ks : List (Nat × Int)) {f g : List Int → Nat}
    (h : ∀ t, t.length = Ks.length → f t = g t) : wsumShift Ks f = wsumShift Ks g :=
  Nat.le_antisymm (wsumShift_le_wsumShift Ks fun t ht => Nat.le_of_eq (h t ht))
    (wsumShift_le_wsumShift Ks fun t ht => Nat.le_of_eq (h t ht).symm)

theorem wsum_congr (Ks : List Nat) {f g : List Int → Nat}
    (h : ∀ t, t.length = Ks.length → f t = g t) : wsum Ks f = wsum Ks g :=
  wsumShift_congr _ fun t ht => h t (by simpa using ht)

theorem wsum_le_wsum (Ks : List Nat) {f g : List Int → Nat}
    (h : ∀ t, t.length = Ks.length → f t ≤ g t) : wsum Ks f ≤ wsum Ks g :=
  wsumShift_le_wsumShift _ fun t ht => h t (by simpa using ht)

theorem wsum_add (Ks : List Nat) (f : List Int → Nat) (c : Nat) :
    wsum Ks (fun t => f t + c) = wsum Ks f + prod Ks * c := by
  induction Ks generalizing f with
  | nil => simp [wsum_nil, prod]
  | cons K Ks ih =>
    rw [wsum_cons, wsum_cons]
    have : (fun x : Nat => wsum Ks fun t => f ((x : Int) :: t) + c) =
        fun x : Nat => (wsum Ks fun t => f ((x : Int) :: t)) + prod Ks * c := by
      funext x; exact ih _
    rw [this, sumTo_add, sumTo_const, prod, Nat.mul_assoc]

theorem wsum_le_prod (Ks : List Nat) {f : List Int → Nat} {F : Nat} (h : ∀ t, f t ≤ F) :
    wsum Ks f ≤ prod Ks * F := by
  induction Ks generalizing f with
  | nil => simpa [wsum_nil, prod] using h []
  | cons K Ks ih =>
    rw [wsum_cons, prod, Nat.mul_assoc]
    exact sumTo_le_const fun x _ => ih fun t => h _

theorem wsum_const (Ks : List Nat) (c : Nat) : wsum Ks (fun _ => c) = prod Ks * c := by
  have := wsum_add Ks (fun _ => 0) c
  simp only [Nat.zero_add] at this
  rw [this]
  have h0 : wsum Ks (fun _ => 0) = 0 :=
    Nat.le_zero.mp (by simpa using wsum_le_prod Ks (f := fun _ => 0) (F := 0) fun _ => Nat.le_refl _)
  rw [h0, Nat.zero_add]

/-! ## Shifting one coordinate -/

/-- Telescoping: `Σ_{x<K} g (x+1) + g 0 = Σ_{x<K} g x + g K`. -/
theorem sumTo_shift_one (K : Nat) (g : Nat → Nat) :
    sumTo K (fun x => g (x + 1)) + g 0 = sumTo K g + g K := by
  induction K with
  | zero => simp [sumTo]
  | succ K ih => simp only [sumTo]; omega

/-- A window of `K` consecutive integers moved by `d` steps to the right changes a sum of a
function bounded by `F` by at most `d * F`, in either direction. -/
theorem sumTo_window_right (K F : Nat) (f : Int → Nat) (hf : ∀ y, f y ≤ F) (a : Int) :
    ∀ d : Nat,
      sumTo K (fun x => f ((x : Int) + (a + d))) ≤ sumTo K (fun x => f ((x : Int) + a)) + d * F ∧
      sumTo K (fun x => f ((x : Int) + a)) ≤ sumTo K (fun x => f ((x : Int) + (a + d))) + d * F
  | 0 => by simp
  | d + 1 => by
    have ih := sumTo_window_right K F f hf a d
    have tel := sumTo_shift_one K (fun x => f ((x : Int) + (a + d)))
    have e : (fun x : Nat => f (((x + 1 : Nat) : Int) + (a + d))) =
        fun x : Nat => f ((x : Int) + (a + ((d + 1 : Nat) : Int))) := by
      funext x; congr 1; push_cast; omega
    rw [e] at tel
    have h0 := hf (((0 : Nat) : Int) + (a + d))
    have hK := hf ((K : Int) + (a + d))
    have hF : (d + 1) * F = d * F + F := Nat.succ_mul d F
    refine ⟨?_, ?_⟩ <;> omega

/-- Shifting the summation window by any integer `s` changes the sum by at most `|s| * F`. -/
theorem sumTo_shift (K F : Nat) (f : Int → Nat) (hf : ∀ y, f y ≤ F) (s : Int) :
    sumTo K (fun x => f ((x : Int) + s)) ≤ sumTo K (fun x => f (x : Int)) + s.natAbs * F ∧
    sumTo K (fun x => f (x : Int)) ≤ sumTo K (fun x => f ((x : Int) + s)) + s.natAbs * F := by
  rcases Int.natAbs_eq s with h | h
  · have := sumTo_window_right K F f hf 0 s.natAbs
    simp only [Int.zero_add, Int.add_zero] at this
    rw [← h] at this
    exact this
  · have := sumTo_window_right K F f hf s s.natAbs
    have e : s + (s.natAbs : Int) = 0 := by omega
    simp only [e, Int.add_zero] at this
    exact ⟨this.2, this.1⟩

/-! ## Shifting every coordinate -/

/-- `Σ_i |s_i| * Π_{j ≠ i} K_j`. -/
def shiftCost : List (Nat × Int) → Nat
  | [] => 0
  | (K, s) :: Ks => s.natAbs * prod (Ks.map Prod.fst) + K * shiftCost Ks

theorem wsumShift_le_prod : ∀ (Ks : List (Nat × Int)) {f : List Int → Nat} {F : Nat},
    (∀ t, f t ≤ F) → wsumShift Ks f ≤ prod (Ks.map Prod.fst) * F
  | [], _, _, h => by simpa [wsumShift, prod] using h []
  | (K, s) :: Ks, _, _, h => by
    simp only [wsumShift, List.map_cons, prod, Nat.mul_assoc]
    exact sumTo_le_const fun x _ => wsumShift_le_prod Ks fun t => h _

/-- **Shift lemma.** Summing a function bounded by `F` over a box, or over the same box moved by
the shifts, differs by at most `shiftCost * F`. -/
theorem wsumShift_close : ∀ (Ks : List (Nat × Int)) (f : List Int → Nat) (F : Nat),
    (∀ t, f t ≤ F) →
      wsumShift Ks f ≤ wsum (Ks.map Prod.fst) f + shiftCost Ks * F ∧
      wsum (Ks.map Prod.fst) f ≤ wsumShift Ks f + shiftCost Ks * F
  | [], f, F, _ => by simp [wsumShift, wsum_nil, shiftCost]
  | (K, s) :: Ks, f, F, hf => by
    -- inner: replace the shifted tail by the unshifted tail, for every head value
    let g : Int → Nat := fun y => wsum (Ks.map Prod.fst) fun t => f (y :: t)
    have hg : ∀ y, g y ≤ prod (Ks.map Prod.fst) * F := fun y =>
      wsum_le_prod _ fun t => hf _
    have inner : ∀ x : Nat,
        wsumShift Ks (fun t => f ((((x : Nat) : Int) + s) :: t)) ≤ g ((x : Int) + s) + shiftCost Ks * F ∧
        g ((x : Int) + s) ≤ wsumShift Ks (fun t => f ((((x : Nat) : Int) + s) :: t)) + shiftCost Ks * F :=
      fun x => wsumShift_close Ks (fun t => f ((((x : Nat) : Int) + s) :: t)) F fun t => hf _
    have up : sumTo K (fun x => wsumShift Ks fun t => f ((((x : Nat) : Int) + s) :: t)) ≤
        sumTo K (fun x => g ((x : Int) + s)) + K * (shiftCost Ks * F) := by
      rw [← sumTo_const, ← sumTo_add]
      exact sumTo_le_sumTo fun x _ => (inner x).1
    have down : sumTo K (fun x => g ((x : Int) + s)) ≤
        sumTo K (fun x => wsumShift Ks fun t => f ((((x : Nat) : Int) + s) :: t)) + K * (shiftCost Ks * F) := by
      rw [← sumTo_const, ← sumTo_add]
      exact sumTo_le_sumTo fun x _ => (inner x).2
    have outer := sumTo_shift K (prod (Ks.map Prod.fst) * F) g hg s
    have hcost : shiftCost ((K, s) :: Ks) * F =
        s.natAbs * (prod (Ks.map Prod.fst) * F) + K * (shiftCost Ks * F) := by
      simp only [shiftCost, Nat.add_mul, Nat.mul_assoc]
    have hw : wsum (((K, s) :: Ks).map Prod.fst) f = sumTo K (fun x => g (x : Int)) := by
      simp only [List.map_cons, wsum_cons]; rfl
    simp only [wsumShift]
    rw [hcost, hw]
    refine ⟨?_, ?_⟩ <;> omega

/-- If every shift is at most `2^-σ` of its radix, the shift cost is at most `length / 2^σ` of the
box. -/
theorem shiftCost_scaled (σ : Nat) : ∀ (Ks : List (Nat × Int)),
    (∀ q ∈ Ks, q.2.natAbs * 2 ^ σ ≤ q.1) →
      shiftCost Ks * 2 ^ σ ≤ Ks.length * prod (Ks.map Prod.fst)
  | [], _ => by simp [shiftCost]
  | (K, s) :: Ks, h => by
    have ih := shiftCost_scaled σ Ks fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hs : s.natAbs * 2 ^ σ ≤ K := h (K, s) List.mem_cons_self
    simp only [shiftCost, List.length_cons, List.map_cons, prod]
    have h1 : s.natAbs * prod (Ks.map Prod.fst) * 2 ^ σ ≤ K * prod (Ks.map Prod.fst) := by
      rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hs
    have h2 : K * shiftCost Ks * 2 ^ σ ≤ K * (Ks.length * prod (Ks.map Prod.fst)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih
    have h3 : (Ks.length + 1) * (K * prod (Ks.map Prod.fst)) =
        K * (Ks.length * prod (Ks.map Prod.fst)) + K * prod (Ks.map Prod.fst) := by
      rw [Nat.succ_mul, Nat.mul_left_comm]
    rw [Nat.add_mul, h3]
    omega

/-! ## Pointwise shift of a tuple -/

/-- `t[i] + s[i]`. -/
def addShift : List Int → List Int → List Int
  | x :: t, s :: ss => (x + s) :: addShift t ss
  | _, _ => []

theorem wsum_addShift : ∀ (Ks : List Nat) (ss : List Int) (f : List Int → Nat),
    ss.length = Ks.length →
      wsum Ks (fun t => f (addShift t ss)) = wsumShift (Ks.zip ss) f
  | [], [], f, _ => rfl
  | K :: Ks, s :: ss, f, h => by
    rw [wsum_cons]
    simp only [List.zip_cons_cons, wsumShift, addShift]
    exact sumTo_congr fun x _ =>
      wsum_addShift Ks ss (fun t => f ((((x : Nat) : Int) + s) :: t)) (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem zip_map_fst : ∀ (Ks : List Nat) (ss : List Int), ss.length = Ks.length →
    (Ks.zip ss).map Prod.fst = Ks
  | [], [], _ => rfl
  | K :: Ks, s :: ss, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [zip_map_fst Ks ss (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Shift lemma for tuples.** -/
theorem wsum_addShift_close (Ks : List Nat) (ss : List Int) (hlen : ss.length = Ks.length)
    (f : List Int → Nat) (F : Nat) (hf : ∀ t, f t ≤ F) :
    wsum Ks (fun t => f (addShift t ss)) ≤ wsum Ks f + shiftCost (Ks.zip ss) * F ∧
    wsum Ks f ≤ wsum Ks (fun t => f (addShift t ss)) + shiftCost (Ks.zip ss) * F := by
  have h := wsumShift_close (Ks.zip ss) f F hf
  rw [zip_map_fst Ks ss hlen] at h
  rw [wsum_addShift Ks ss f hlen]
  exact h

/-! ## The round -/

/-- `Σ_i row[i] * x[i]`. -/
def dot : List Nat → List Int → Int
  | r :: row, x :: xs => (r : Int) * x + dot row xs
  | _, _ => 0

theorem dot_addShift : ∀ (row : List Nat) (x s : List Int), x.length = s.length →
    dot row (addShift x s) = dot row x + dot row s
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], [], _ => by simp [dot, addShift]
  | r :: row, x :: xs, s :: ss, h => by
    simp only [addShift, dot]
    rw [dot_addShift row xs ss (by simpa using h), Int.mul_add]
    omega
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

/-- The correction integers `R c = Σ_i M c i * h i - v c + p * e c` of a message with masked sums
`h`, for the statement `v`. -/
def corrections (p : Nat) : List (List Nat) → List Int → List Int → List Int → List Int
  | row :: M, v :: vs, h, e :: es => (dot row h - v + (p : Int) * e) :: corrections p M vs h es
  | _, _, _, _ => []

/-- A message `(hat, R)` as one list. -/
def message (p : Nat) (M : List (List Nat)) (v : List Int) (h e : List Int) : List Int :=
  h ++ corrections p M v h e

/-- The simulator: `hat` and the correction quotients are its coins. Built from the statement
`(p, M, v)` only. -/
def simView (p : Nat) (M : List (List Nat)) (v : List Int) (h e : List Int) : List Int :=
  message p M v h e

/-- The prover's message for column sums `mu` and masks `b`, `e`: `hat = mu + b` and
`R c = Σ_i M c i * b i + p * e c`. -/
def realView (p : Nat) (M : List (List Nat)) (mu : List Int) (b e : List Int) : List Int :=
  addShift b mu ++ corrections p M (M.map fun _ => 0) b e

/-- The statement of a witness: `v c = (Σ_i M c i * mu i) % p`. -/
def statement (p : Nat) (M : List (List Nat)) (mu : List Int) : List Int :=
  M.map fun row => dot row mu % (p : Int)

/-- The quotients `(Σ_i M c i * mu i) / p` the masks `e` have to hide, negated. -/
def quotShift (p : Nat) (M : List (List Nat)) (mu : List Int) : List Int :=
  M.map fun row => -(dot row mu / (p : Int))

theorem corrections_real_eq (p : Nat) (mu b : List Int) (hb : b.length = mu.length) :
    ∀ (M : List (List Nat)) (e : List Int), e.length = M.length →
      corrections p M (M.map fun _ => 0) b e =
        corrections p M (statement p M mu) (addShift b mu) (addShift e (quotShift p M mu))
  | [], _, _ => by simp [corrections]
  | row :: M, e :: es, h => by
    simp only [List.map_cons, statement, quotShift, addShift, corrections]
    have ih := corrections_real_eq p mu b hb M es (by simpa using h)
    simp only [statement, quotShift] at ih
    rw [ih, dot_addShift row b mu hb]
    congr 1
    have hdiv := Int.emod_add_mul_ediv (dot row mu) (p : Int)
    rw [Int.mul_add, Int.mul_neg]
    omega
  | _ :: _, [], h => by simp at h

/-- The prover's message is the simulator's message at shifted coins. -/
theorem realView_eq_simView (p : Nat) (M : List (List Nat)) (mu b e : List Int)
    (hb : b.length = mu.length) (he : e.length = M.length) :
    realView p M mu b e =
      simView p M (statement p M mu) (addShift b mu) (addShift e (quotShift p M mu)) := by
  simp only [realView, simView, message]
  rw [corrections_real_eq p mu b hb M e he]

/-- The number of mask choices `(b, e)` with `b i < Kb i`, `e c < Ke c` on which `D` accepts. -/
def accepts (Kb Ke : List Nat) (view : List Int → List Int → List Int) (D : List Int → Bool) : Nat :=
  wsum Kb fun b => wsum Ke fun e => (D (view b e)).toNat

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-- **Statistical distance of the masked round and its simulator, exact form.** For every test
`D`, the acceptance counts differ by at most the shift costs of the two mask boxes. -/
theorem masked_round_close (p : Nat) (M : List (List Nat)) (mu : List Int) (Kb Ke : List Nat)
    (hKb : Kb.length = mu.length) (hKe : Ke.length = M.length) (D : List Int → Bool) :
    accepts Kb Ke (realView p M mu) D ≤ accepts Kb Ke (simView p M (statement p M mu)) D +
      (shiftCost (Kb.zip mu) * prod Ke + prod Kb * shiftCost (Ke.zip (quotShift p M mu))) ∧
    accepts Kb Ke (simView p M (statement p M mu)) D ≤ accepts Kb Ke (realView p M mu) D +
      (shiftCost (Kb.zip mu) * prod Ke + prod Kb * shiftCost (Ke.zip (quotShift p M mu))) := by
  have hq : (quotShift p M mu).length = Ke.length := by simp [quotShift, hKe]
  -- the real count, rewritten through the simulator at shifted coins
  have hreal : accepts Kb Ke (realView p M mu) D =
      wsum Kb fun b => wsum Ke fun e =>
        (D (simView p M (statement p M mu) (addShift b mu) (addShift e (quotShift p M mu)))).toNat := by
    refine wsum_congr Kb fun b hb => wsum_congr Ke fun e he => ?_
    rw [realView_eq_simView p M mu b e (by omega) (by omega)]
  generalize statement p M mu = v at hreal ⊢
  generalize quotShift p M mu = q at hreal hq ⊢
  -- the simulator's count for a fixed `hat`
  let inner : List Int → Nat := fun h => wsum Ke fun e => (D (simView p M v h e)).toNat
  have hinner : ∀ h, inner h ≤ prod Ke := fun h => by
    simpa using wsum_le_prod Ke (F := 1) fun e => toNat_le_one _
  -- shift the `e` coins back, for every `b`
  have he_close : ∀ b : List Int,
      (wsum Ke fun e => (D (simView p M v (addShift b mu) (addShift e q))).toNat) ≤
        inner (addShift b mu) + shiftCost (Ke.zip q) ∧
      inner (addShift b mu) ≤
        (wsum Ke fun e => (D (simView p M v (addShift b mu) (addShift e q))).toNat) +
          shiftCost (Ke.zip q) := fun b => by
    have := wsum_addShift_close Ke q hq (fun e => (D (simView p M v (addShift b mu) e)).toNat) 1
      fun e => toNat_le_one _
    simpa using this
  -- shift the `b` coins back
  have hb_close := wsum_addShift_close Kb mu (by omega) inner (prod Ke) hinner
  have h1 : accepts Kb Ke (realView p M mu) D ≤
      wsum Kb (fun b => inner (addShift b mu)) + prod Kb * shiftCost (Ke.zip q) := by
    rw [hreal, ← wsum_add]
    exact wsum_le_wsum Kb fun b _ => (he_close b).1
  have h2 : wsum Kb (fun b => inner (addShift b mu)) ≤
      accepts Kb Ke (realView p M mu) D + prod Kb * shiftCost (Ke.zip q) := by
    rw [hreal, ← wsum_add]
    exact wsum_le_wsum Kb fun b _ => (he_close b).2
  have hsim : accepts Kb Ke (simView p M v) D = wsum Kb inner := rfl
  rw [hsim]
  refine ⟨?_, ?_⟩ <;> omega

theorem prod_replicate (n K : Nat) : prod (List.replicate n K) = K ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, prod, ih, Nat.pow_succ, Nat.mul_comm]

/-- **Statistical distance of the masked round and its simulator.** With `n` masks below `2^kb`
and `m` masks below `2^ke`, if every column sum `mu i` is at most `2^(kb - s)` in absolute value
and every quotient `(Σ_i M c i * mu i) / p` at most `2^(ke - s)`, then for every test `D` the
acceptance counts on the prover's message and on the simulator's message differ by at most
`(n + m) / 2^s` of the `2^(kb n + ke m)` mask choices. -/
theorem masked_round_statistical_distance (p : Nat) (M : List (List Nat)) (mu : List Int)
    (kb ke s : Nat)
    (hmu : ∀ x ∈ mu, x.natAbs * 2 ^ s ≤ 2 ^ kb)
    (hquot : ∀ row ∈ M, (dot row mu / (p : Int)).natAbs * 2 ^ s ≤ 2 ^ ke)
    (D : List Int → Bool) :
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate M.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length
    let real := accepts Kb Ke (realView p M mu) D
    let sim := accepts Kb Ke (simView p M (statement p M mu)) D
    real * 2 ^ s ≤ sim * 2 ^ s + (mu.length + M.length) * total ∧
    sim * 2 ^ s ≤ real * 2 ^ s + (mu.length + M.length) * total := by
  intro Kb Ke total real sim
  show accepts Kb Ke (realView p M mu) D * 2 ^ s ≤
      accepts Kb Ke (simView p M (statement p M mu)) D * 2 ^ s +
        (mu.length + M.length) * ((2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length) ∧
    accepts Kb Ke (simView p M (statement p M mu)) D * 2 ^ s ≤
      accepts Kb Ke (realView p M mu) D * 2 ^ s +
        (mu.length + M.length) * ((2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length)
  have htot : total = (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length := rfl
  rw [← htot]
  have hclose := masked_round_close p M mu Kb Ke (by simp [Kb]) (by simp [Ke]) D
  have hpb : prod Kb = (2 ^ kb) ^ mu.length := prod_replicate _ _
  have hpe : prod Ke = (2 ^ ke) ^ M.length := prod_replicate _ _
  have hzb : ∀ q ∈ Kb.zip mu, q.2.natAbs * 2 ^ s ≤ q.1 := fun q hq => by
    have h1 := List.of_mem_zip hq
    have : q.1 = 2 ^ kb := List.eq_of_mem_replicate h1.1
    rw [this]; exact hmu _ h1.2
  have hze : ∀ q ∈ Ke.zip (quotShift p M mu), q.2.natAbs * 2 ^ s ≤ q.1 := fun q hq => by
    have h1 := List.of_mem_zip hq
    have : q.1 = 2 ^ ke := List.eq_of_mem_replicate h1.1
    rw [this]
    obtain ⟨row, hrow, hr⟩ := List.mem_map.mp h1.2
    rw [← hr, Int.natAbs_neg]; exact hquot row hrow
  have cb := shiftCost_scaled s _ hzb
  have ce := shiftCost_scaled s _ hze
  rw [zip_map_fst Kb mu (by simp [Kb]), hpb] at cb
  rw [zip_map_fst Ke _ (by simp [Ke, quotShift]), hpe] at ce
  have lb : (Kb.zip mu).length = mu.length := by simp [Kb]
  have le : (Ke.zip (quotShift p M mu)).length = M.length := by simp [Ke, quotShift]
  rw [lb] at cb
  rw [le] at ce
  rw [hpb, hpe] at hclose
  -- err * 2^s ≤ (n + m) * total
  have herr : (shiftCost (Kb.zip mu) * (2 ^ ke) ^ M.length +
      (2 ^ kb) ^ mu.length * shiftCost (Ke.zip (quotShift p M mu))) * 2 ^ s ≤
      (mu.length + M.length) * total := by
    have e1 : shiftCost (Kb.zip mu) * (2 ^ ke) ^ M.length * 2 ^ s ≤ mu.length * total := by
      rw [Nat.mul_right_comm]
      calc shiftCost (Kb.zip mu) * 2 ^ s * (2 ^ ke) ^ M.length
          ≤ mu.length * (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length := Nat.mul_le_mul_right _ cb
        _ = mu.length * total := Nat.mul_assoc _ _ _
    have e2 : (2 ^ kb) ^ mu.length * shiftCost (Ke.zip (quotShift p M mu)) * 2 ^ s ≤
        M.length * total := by
      rw [Nat.mul_assoc]
      calc (2 ^ kb) ^ mu.length * (shiftCost (Ke.zip (quotShift p M mu)) * 2 ^ s)
          ≤ (2 ^ kb) ^ mu.length * (M.length * (2 ^ ke) ^ M.length) := Nat.mul_le_mul_left _ ce
        _ = M.length * total := Nat.mul_left_comm _ _ _
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add e1 e2
  have m1 := Nat.mul_le_mul_right (2 ^ s) hclose.1
  have m2 := Nat.mul_le_mul_right (2 ^ s) hclose.2
  rw [Nat.add_mul] at m1 m2
  refine ⟨?_, ?_⟩ <;> omega

/-! ## The parameter shape of the bridge -/

theorem dot_bounds (W B : Nat) : ∀ (row : List Nat) (mu : List Int),
    (∀ r ∈ row, r ≤ W) → (∀ x ∈ mu, 0 ≤ x ∧ x ≤ (B : Int)) →
      0 ≤ dot row mu ∧ dot row mu ≤ ((W * (B * mu.length) : Nat) : Int)
  | [], _, _, _ => by simp [dot]; exact Int.natCast_nonneg _
  | _ :: _, [], _, _ => by simp [dot]
  | r :: row, x :: mu, hr, hx => by
    have ih := dot_bounds W B row mu (fun r' h => hr r' (List.mem_cons_of_mem _ h))
      (fun x' h => hx x' (List.mem_cons_of_mem _ h))
    have hr0 : r ≤ W := hr r List.mem_cons_self
    obtain ⟨hx0, hxB⟩ := hx x List.mem_cons_self
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    have hk : k ≤ B := by omega
    have hmul : r * k ≤ W * B := Nat.mul_le_mul hr0 hk
    have hsplit : W * (B * (mu.length + 1)) = W * (B * mu.length) + W * B := by
      rw [Nat.mul_succ, Nat.mul_add]
    simp only [dot, List.length_cons]
    rw [hsplit]
    have hc : ((r : Int) * (k : Int)) = ((r * k : Nat) : Int) := by push_cast; rfl
    rw [hc]
    refine ⟨?_, ?_⟩ <;> omega

/-- For weights at most the modulus and nonnegative sums below `B`, each quotient is at
most `B * n`. -/
theorem quot_bound (p B : Nat) (row : List Nat) (mu : List Int)
    (hrow : ∀ r ∈ row, r ≤ p) (hmu : ∀ x ∈ mu, 0 ≤ x ∧ x ≤ (B : Int)) :
    (dot row mu / (p : Int)).natAbs ≤ B * mu.length := by
  obtain ⟨h0, h1⟩ := dot_bounds p B row mu hrow hmu
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hd] at h1 ⊢
  have hle : d ≤ p * (B * mu.length) := by omega
  have : ((d : Int) / (p : Int)) = ((d / p : Nat) : Int) := by norm_cast
  rw [this, Int.natAbs_natCast]
  exact Nat.div_le_of_le_mul hle

/-- **The bridge's mask sizes give statistical distance `(n + m) / 2^s`.** For a modulus
`p ≤ 2^61`, weights at most `p`, `n ≤ 2^(l2 + 3)` column sums with `0 ≤ mu i ≤ p * 2^l1`, masks
of `kb = 61 + l1 + s` and `ke = 64 + l1 + l2 + s` bits (the values `BitzParams::with_split`
computes for `s = MASK_SLACK_BITS`). -/
theorem bitz_masked_round_distance (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61)
    (M : List (List Nat)) (mu : List Int)
    (hM : ∀ row ∈ M, ∀ r ∈ row, r ≤ p)
    (hmu : ∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int))
    (hn : mu.length ≤ 2 ^ (l2 + 3))
    (D : List Int → Bool) :
    let kb := 61 + l1 + s
    let ke := 64 + l1 + l2 + s
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate M.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length
    let real := accepts Kb Ke (realView p M mu) D
    let sim := accepts Kb Ke (simView p M (statement p M mu)) D
    real * 2 ^ s ≤ sim * 2 ^ s + (mu.length + M.length) * total ∧
    sim * 2 ^ s ≤ real * 2 ^ s + (mu.length + M.length) * total := by
  have hB : p * 2 ^ l1 ≤ 2 ^ (61 + l1) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hp
  refine masked_round_statistical_distance p M mu (61 + l1 + s) (64 + l1 + l2 + s) s ?_ ?_ D
  · intro x hx
    obtain ⟨h0, h1⟩ := hmu x hx
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Int.natAbs_natCast, Nat.pow_add 2 (61 + l1) s]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega) hB)
  · intro row hrow
    have hq := quot_bound p (p * 2 ^ l1) row mu (hM row hrow) hmu
    have h2 : p * 2 ^ l1 * mu.length ≤ 2 ^ (64 + l1 + l2) := by
      have e : 2 ^ (64 + l1 + l2) = 2 ^ (61 + l1) * 2 ^ (l2 + 3) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [e]; exact Nat.mul_le_mul hB hn
    rw [Nat.pow_add 2 (64 + l1 + l2) s]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hq h2)


/-! ## The simulator that refuses negative corrections

`simulate_masked_round` in Rust returns no message when a simulated correction is negative (a
`U256` cannot hold it). The prover's corrections are never negative, so mapping every message to
`none` exactly when it has a negative entry changes nothing on the prover's side; a test of the
mapped messages is a test of the unmapped ones, and `bitz_masked_round_abort_distance` has the
same bound as `bitz_masked_round_distance`. -/

/-- `some x` when every entry of `x` is nonnegative, `none` otherwise. -/
def refuseNegative (x : List Int) : Option (List Int) :=
  if x.all (fun z => decide (0 ≤ z)) then some x else none

/-- `wsum` only evaluates its function at tuples of nonnegative integers. -/
theorem wsum_congr_nat : ∀ (Ks : List Nat) {f g : List Int → Nat},
    (∀ t : List Int, t.length = Ks.length → (∀ z ∈ t, 0 ≤ z) → f t = g t) → wsum Ks f = wsum Ks g
  | [], _, _, h => h [] rfl (fun _ hz => absurd hz List.not_mem_nil)
  | K :: Ks, f, g, h => by
    rw [wsum_cons, wsum_cons]
    refine sumTo_congr fun x _ => wsum_congr_nat Ks fun t ht hnn => h _ (by simp [ht]) ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Int.natCast_nonneg x
    · exact hnn z hz

theorem dot_nonneg : ∀ (row : List Nat) (x : List Int), (∀ z ∈ x, 0 ≤ z) → 0 ≤ dot row x
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | r :: row, z :: x, h => by
    simp only [dot]
    have h1 : 0 ≤ (r : Int) * z := Int.mul_nonneg (Int.natCast_nonneg r) (h z List.mem_cons_self)
    have h2 := dot_nonneg row x fun w hw => h w (List.mem_cons_of_mem _ hw)
    omega

theorem addShift_nonneg : ∀ (b s : List Int), (∀ z ∈ b, 0 ≤ z) → (∀ z ∈ s, 0 ≤ z) →
    ∀ z ∈ addShift b s, 0 ≤ z
  | x :: b, y :: s, hb, hs, z, hz => by
    simp only [addShift, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Int.add_nonneg (hb x List.mem_cons_self) (hs y List.mem_cons_self)
    · exact addShift_nonneg b s (fun w hw => hb w (List.mem_cons_of_mem _ hw))
        (fun w hw => hs w (List.mem_cons_of_mem _ hw)) z hz
  | [], _, _, _, z, hz => by simp [addShift] at hz
  | _ :: _, [], _, _, z, hz => by simp [addShift] at hz

theorem corrections_zero_nonneg (p : Nat) (b : List Int) (hb : ∀ z ∈ b, 0 ≤ z) :
    ∀ (M : List (List Nat)) (e : List Int), (∀ z ∈ e, 0 ≤ z) →
      ∀ z ∈ corrections p M (M.map fun _ => 0) b e, 0 ≤ z
  | row :: M, x :: e, he, z, hz => by
    simp only [List.map_cons, corrections, List.mem_cons] at hz
    rcases hz with rfl | hz
    · have h1 := dot_nonneg row b hb
      have h2 : 0 ≤ (p : Int) * x := Int.mul_nonneg (Int.natCast_nonneg p) (he x List.mem_cons_self)
      omega
    · exact corrections_zero_nonneg p b hb M e (fun w hw => he w (List.mem_cons_of_mem _ hw)) z hz
  | [], _, _, z, hz => by simp [corrections] at hz
  | _ :: _, [], _, z, hz => by simp [corrections] at hz

/-- The prover's message has no negative entry. -/
theorem realView_nonneg (p : Nat) (M : List (List Nat)) (mu b e : List Int)
    (hmu : ∀ z ∈ mu, 0 ≤ z) (hb : ∀ z ∈ b, 0 ≤ z) (he : ∀ z ∈ e, 0 ≤ z) :
    refuseNegative (realView p M mu b e) = some (realView p M mu b e) := by
  have h : ∀ z ∈ realView p M mu b e, 0 ≤ z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact addShift_nonneg b mu hb hmu z hz
    · exact corrections_zero_nonneg p b hb M e he z hz
  have hall : (realView p M mu b e).all (fun z => decide (0 ≤ z)) = true :=
    List.all_eq_true.mpr fun z hz => decide_eq_true (h z hz)
  simp only [refuseNegative, hall, ite_true]

/-- **The refusing simulator.** For every test `D` on messages and refusals, the prover's
message (which is never refused) and the simulator's message mapped through `refuseNegative`
are accepted with counts within the bound of `bitz_masked_round_distance`. -/
theorem bitz_masked_round_abort_distance (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61)
    (M : List (List Nat)) (mu : List Int)
    (hM : ∀ row ∈ M, ∀ r ∈ row, r ≤ p)
    (hmu : ∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int))
    (hn : mu.length ≤ 2 ^ (l2 + 3))
    (D : Option (List Int) → Bool) :
    let kb := 61 + l1 + s
    let ke := 64 + l1 + l2 + s
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate M.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length
    let real := accepts Kb Ke (realView p M mu) (fun x => D (some x))
    let sim := accepts Kb Ke (simView p M (statement p M mu)) (fun x => D (refuseNegative x))
    real * 2 ^ s ≤ sim * 2 ^ s + (mu.length + M.length) * total ∧
    sim * 2 ^ s ≤ real * 2 ^ s + (mu.length + M.length) * total := by
  intro kb ke Kb Ke total real sim
  have hreal : real = accepts Kb Ke (realView p M mu) (fun x => D (refuseNegative x)) := by
    show (wsum Kb fun b => wsum Ke fun e => (D (some (realView p M mu b e))).toNat) =
      wsum Kb fun b => wsum Ke fun e => (D (refuseNegative (realView p M mu b e))).toNat
    refine wsum_congr_nat Kb fun b _ hb => wsum_congr_nat Ke fun e _ he => ?_
    rw [realView_nonneg p M mu b e (fun z hz => (hmu z hz).1) hb he]
  rw [hreal]
  exact bitz_masked_round_distance p l1 l2 s hp M mu hM hmu hn (fun x => D (refuseNegative x))

/-! ## Falsifiers -/

/-- The first entry of a message is below `k`. -/
def headBelow (k : Int) (t : List Int) : Bool :=
  match t with
  | x :: _ => decide (x < k)
  | [] => false

/-- Without masks (one mask value: `0`) the message is `mu` itself, and two witnesses of the same
statement are told apart with certainty: `mu = [0]` and `mu = [7]` both have residue `0` modulo
`7`, and the test "first entry below `1`" accepts the first always and the second never. -/
theorem falsifier_unmasked_round_separates :
    statement 7 [[1]] [0] = statement 7 [[1]] [7] ∧
    accepts [1] [1] (realView 7 [[1]] [0]) (headBelow 1) = 1 ∧
    accepts [1] [1] (realView 7 [[1]] [7]) (headBelow 1) = 0 := by
  decide

/-- A mask range no larger than the masked value hides nothing: with `mu = [8]` and masks below
`8`, the prover's `hat` is never below `8` and the simulator's always is. The hypothesis
`mu i * 2^s ≤ 2^kb` of `masked_round_statistical_distance` fails here for every `s ≥ 1`. -/
theorem falsifier_short_mask_separates :
    accepts [8] [8] (realView 7 [[1]] [8]) (headBelow 8) = 0 ∧
    accepts [8] [8] (simView 7 [[1]] (statement 7 [[1]] [8])) (headBelow 8) = 64 := by
  decide

end Dsig.Crypto.BitzMaskedRound
