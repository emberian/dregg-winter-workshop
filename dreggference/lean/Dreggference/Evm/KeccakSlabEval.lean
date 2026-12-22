-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabFold

/-!
# The bucket sums are the constraint matrix's weight

`WordRowsSpec.weightOf` is the weight of a list of row entries at two points, and by `weightOf_eq_mle2` the multilinear
extension of their sparse matrix; `constOf` is the same for the rows' constants. Here the sums that `fWeights`, `fFold` and
`fConst` compute are shown to be these, for the entries that a key's bytes hold (`KeccakSlabWeights.keyEnts`):

* `fold_sum`: the fold of the buckets over the ops is the sum of the terms' weights;
* `copies_weight`: with `2^k` aligned copies of the rows and the words, the weight of all the copies' entries is one copy's
  times `∏_j (1 + r_i[j'] + ρ_w[j''])`;
* `weight_eq`, `const_eq`: the contract's values are `weightOf` of the copies' entries and `constOf` of the copies' constants.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.KeccakSlab
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit (SlabShiftOp)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Verifier.WiringSpec (sumList)
open Dsig.Verifier.WordRowsSpec (Entry ConstEntry packOp kernel opBits sideW weightOf constOf sumList_append sumList_mul_left sumList_flatMap sumList_range)
set_option autoImplicit false

/-! ## Shifts as they stand in the key -/

theorem u8' {a : Nat} (h : a < 256) : (UInt8.ofNat a).toNat = a := by simp [UInt8.toNat_ofNat']; omega

/-- The weight of a term's shift, by its canonical amount. -/
theorem live_bil {t a : Nat} (ht : t ≤ 7) (ha : a < 256) (h0 : t = 0 → a = 0) (r ρ : Nat → F) :
    bil (opOf t a) r ρ = match live t a with | some b => bil (opOf t b) r ρ | none => zero := by
  have ea := u8' ha
  have same : ∀ b, b < 256 → (∀ x, x < 64 → (opOf t a).src x = (opOf t b).src x) → bil (opOf t a) r ρ = bil (opOf t b) r ρ := fun b _ h =>
    sumTo_congr 64 fun x hx => by rw [h x hx]
  have dead : (∀ x, x < 64 → (opOf t a).src x = none) → bil (opOf t a) r ρ = zero := fun h => sumTo_eq_zero 64 fun x hx => by rw [h x hx]
  have r : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0 rfl]; rfl
  · by_cases q : a < 64
    · simp [live, q]
    · simp only [live, q, true_or, ite_true, ite_false]
      exact dead fun x hx => by simp only [opOf, SlabShiftOp.src, ea]; rw [ite_eq_right (by omega)]
  · by_cases q : a < 64
    · simp [live, q]
    · simp only [live, q, or_true, ite_true, ite_false]
      exact dead fun x hx => by simp only [opOf, SlabShiftOp.src, ea]; rw [ite_eq_right (by omega)]
  · simp only [live, show ¬ (3 = 1 ∨ 3 = 2) by decide, ite_true, ite_false]
    exact same _ (by omega) fun x hx => by simp only [opOf, SlabShiftOp.src, ea, u8' (show min a 63 < 256 by omega), show min (min a 63) 63 = min a 63 by omega]
  · simp only [live, show ¬ (4 = 1 ∨ 4 = 2) by decide, show ¬ (4 = 3) by decide, ite_true, ite_false]
    exact same _ (by omega) fun x hx => by simp only [opOf, SlabShiftOp.src, ea, u8' (show a % 32 < 256 by omega), Nat.mod_mod]
  · simp only [live, show ¬ (5 = 1 ∨ 5 = 2) by decide, show ¬ (5 = 3) by decide, show ¬ (5 = 4) by decide, ite_true, ite_false]
    exact same _ (by omega) fun x hx => by simp only [opOf, SlabShiftOp.src, ea, u8' (show a % 64 < 256 by omega), Nat.mod_mod]
  · by_cases q : a < 32
    · simp [live, q]
    · simp only [live, q, show ¬ (6 = 1 ∨ 6 = 2) by decide, show ¬ (6 = 3) by decide, show ¬ (6 = 4) by decide, show ¬ (6 = 5) by decide, true_or, ite_true, ite_false]
      exact dead fun x hx => by simp only [opOf, SlabShiftOp.src, ea]; rw [ite_eq_right (by omega)]
  · by_cases q : a < 32
    · simp [live, q]
    · simp only [live, q, show ¬ (7 = 1 ∨ 7 = 2) by decide, show ¬ (7 = 3) by decide, show ¬ (7 = 4) by decide, show ¬ (7 = 5) by decide, or_true, ite_true, ite_false]
      exact dead fun x hx => by simp only [opOf, SlabShiftOp.src, ea]; rw [ite_eq_right (by omega)]

/-! ## The fold of the buckets -/

/-- `1`, `γ`, `γ²` for the sides. -/
def sideF (γ γ2 : F) (σ : Nat) : F := sideW [one, γ, γ2] σ

/-- A term's weight. -/
def entW (γ γ2 : F) (eI eW r ρ : Nat → F) (e : Ent) : F := mul (mul (sideF γ γ2 e.side) (eI e.row)) (mul (eW e.word) (bil (opOf e.tag e.arg) r ρ))

theorem comb_add (γ γ2 : F) (A B : Nat → F) (op : Nat) : comb γ γ2 (fun s => add (A s) (B s)) op = add (comb γ γ2 A op) (comb γ γ2 B op) := by
  simp only [comb, LawfulCommRing.left_distrib]
  have e : ∀ a b c d e f : F, add (add a b) (add (add c d) (add e f)) = add (add a (add c e)) (add b (add d f)) := by
    intro a b c d e f
    have x := LawfulCommRing.add_assoc (R := F)
    have y := LawfulCommRing.add_comm (R := F)
    rw [x, x, x, x, ← x d e f, y d e, x e d f, ← x b c, y b c, x c b, ← x b e, y b e, x e b]
  exact e _ _ _ _ _ _

theorem fold_one {γ γ2 : F} {eI eW r ρ : Nat → F} {e : Ent} {W : Nat} (ok : e.Ok W) (hs : e.side < 3) (ha : e.arg < 256) :
    sumTo (opTerm γ γ2 (fun s => if e.slot = some s then mul (eI e.row) (eW e.word) else zero) r ρ) 512 = entW γ γ2 eI eW r ρ e := by
  have zm := LawfulCommRing.zero_mul (R := F)
  have mz := LawfulCommRing.mul_zero (R := F)
  have za := LawfulCommRing.zero_add (R := F)
  have az := LawfulCommRing.add_zero (R := F)
  unfold entW
  rw [live_bil ok.tag ha ok.id]
  cases hl : live e.tag e.arg with
  | none =>
    have hn : e.slot = none := by unfold Ent.slot; rw [hl]; rfl
    simp only [mz]
    exact sumTo_eq_zero 512 fun op _ => by simp only [opTerm, comb, hn, reduceCtorEq, ite_false, mz, za, zm]
  | some b =>
    have cn := live_canon ok.tag hl
    have ht := ok.tag
    have he : e.slot = some (512 * e.side + (64 * e.tag + b)) := by unfold Ent.slot; rw [hl]; show some (512 * e.side + 64 * e.tag + b) = _; rw [Nat.add_assoc]
    have h64 := cn.2.1
    rw [Dsig.Compiler.UniformRowBlockSound.sumTo_unique _ 512 (64 * e.tag + b) (by omega) fun op ho hne => ?_]
    · simp only [opTerm, comb, he, Option.some.injEq]
      rw [show (64 * e.tag + b) / 64 = e.tag by omega, show (64 * e.tag + b) % 64 = b by omega, ← LawfulCommRing.mul_assoc]
      congr 1
      rcases (by omega : e.side = 0 ∨ e.side = 1 ∨ e.side = 2) with h | h | h <;> rw [h]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mz, mz, az, az]; show _ = mul (mul one _) _; rw [LawfulCommRing.one_mul]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), mz, az, za]; exact (LawfulCommRing.mul_assoc _ _ _).symm
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), mz, za, za]; exact (LawfulCommRing.mul_assoc _ _ _).symm
    · simp only [opTerm, comb, he, Option.some.injEq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mz, mz, az, az, zm]

/-- **The fold over the ops is the sum over the terms.** -/
theorem fold_sum {γ γ2 : F} {eI eW r ρ : Nat → F} {W : Nat} : ∀ {es : List Ent}, (∀ e ∈ es, e.Ok W ∧ e.side < 3 ∧ e.arg < 256) →
    sumTo (opTerm γ γ2 (bsum eI eW es) r ρ) 512 = sumList (es.map (entW γ γ2 eI eW r ρ))
  | [], _ => sumTo_eq_zero 512 fun op _ => by
      show mul (add zero (add (mul γ zero) (mul γ2 zero))) _ = zero
      rw [LawfulCommRing.mul_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero, LawfulCommRing.add_zero, LawfulCommRing.zero_mul]
  | e :: es, h => by
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    have ih := fold_sum (γ := γ) (γ2 := γ2) (eI := eI) (eW := eW) (r := r) (ρ := ρ) fun x hx => h x (List.mem_cons_of_mem _ hx)
    show _ = add (entW γ γ2 eI eW r ρ e) (sumList (es.map (entW γ γ2 eI eW r ρ)))
    rw [← ih, ← fold_one h1 h2 h3, ← sumTo_add_fn]
    refine sumTo_congr 512 fun op _ => ?_
    simp only [opTerm]
    rw [← LawfulCommRing.right_distrib, ← comb_add]; rfl

theorem ent_arg_lt {data : Bytes} {O T N : Nat} {e : Ent} (h : e ∈ keyEnts data O T N) : e.side < 3 ∧ e.arg < 256 := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
  refine ⟨(rowEnts_mem h).2, ?_⟩
  obtain ⟨σ, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- A bucket that is not zero belongs to a term. -/
theorem bsum_canon {eI eW : Nat → F} {W : Nat} : ∀ {es : List Ent}, (∀ e ∈ es, e.Ok W ∧ e.side < 3) → ∀ s, bsum eI eW es s ≠ zero → Canon (s % 512 / 64) (s % 64)
  | [], _, _, h => absurd rfl h
  | e :: es, hk, s, h => by
    by_cases q : e.slot = some s
    · obtain ⟨b, hl, rfl⟩ := Option.map_eq_some_iff.1 q
      obtain ⟨ok, hs⟩ := hk e List.mem_cons_self
      have cn := live_canon ok.tag hl
      have := cn.1; have := cn.2.1
      rw [show (512 * e.side + 64 * e.tag + b) % 512 / 64 = e.tag by omega, show (512 * e.side + 64 * e.tag + b) % 64 = b by omega]; exact cn
    · refine bsum_canon (eI := eI) (eW := eW) (es := es) (fun x hx => hk x (List.mem_cons_of_mem _ hx)) s fun z => h ?_
      show add (if e.slot = some s then _ else zero) (bsum eI eW es s) = zero
      rw [ite_eq_right q, z, LawfulCommRing.add_zero]

/-! ## Copies -/

theorem eqN_split (z : Nat → F) (a : Nat) {x : Nat} (hx : x < 2 ^ a) (c : Nat) : ∀ b, eqN z (a + b) (2 ^ a * c + x) = mul (eqN z a x) (eqN (fun j => z (a + j)) b c)
  | 0 => by
    show eqN z a _ = mul _ one
    rw [LawfulCommRing.mul_one]; exact eqN_mod z a _ _ (by rw [Nat.mul_add_mod])
  | b + 1 => by
    show mul (eqN z (a + b) _) _ = mul (eqN z a x) (mul (eqN (fun j => z (a + j)) b c) _)
    rw [eqN_split z a hx c b, LawfulCommRing.mul_assoc]
    congr 2
    show (if (2 ^ a * c + x).testBit (a + b) then z (a + b) else add one (z (a + b))) = _
    rw [show (2 ^ a * c + x).testBit (a + b) = c.testBit b by rw [Nat.testBit_two_pow_mul_add _ hx, ite_eq_right (by omega), show a + b - a = b by omega]]

/-- `∑_c eq(a, c) eq(b, c) = ∏ (1 + a_j + b_j)`. -/
theorem sum_eqq (a b : Nat → F) : ∀ k, sumTo (fun c => mul (eqN a k c) (eqN b k c)) (2 ^ k) = eqq a b k
  | 0 => by show add zero (mul one one) = one; rw [LawfulCommRing.zero_add, LawfulCommRing.one_mul]
  | k + 1 => by
    have h := peq_eq (b k) (a k)
    rw [Nat.pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, sumTo_cat, ← sumTo_add_fn, eqq, ← sum_eqq a b k, ← sumTo_mul_fn]
    refine sumTo_congr _ fun c hc => ?_
    have b0 : c.testBit k = false := Nat.testBit_lt_two_pow hc
    have b1 : (2 ^ k + c).testBit k = true := by rw [Nat.testBit_two_pow_add_eq, b0]; rfl
    simp only [eqN, eqN_low _ k k c (Nat.le_refl _), b0, b1, Bool.false_eq_true, ite_true, ite_false]
    rw [factor, LawfulCommRing.add_comm (b k) (a k)] at *
    rw [show add (mul (add one (a k)) (add one (b k))) (mul (a k) (b k)) = add one (add (a k) (b k)) from h]

/-- `∑_c eq(a, c) = 1`. -/
theorem sum_one (a : Nat → F) : ∀ k, sumTo (eqN a k) (2 ^ k) = one
  | 0 => LawfulCommRing.zero_add _
  | k + 1 => by
    rw [Nat.pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, sumTo_cat, ← sumTo_add_fn, ← sum_one a k]
    refine sumTo_congr _ fun c hc => ?_
    have b0 : c.testBit k = false := Nat.testBit_lt_two_pow hc
    have b1 : (2 ^ k + c).testBit k = true := by rw [Nat.testBit_two_pow_add_eq, b0]; rfl
    simp only [eqN, eqN_low _ k k c (Nat.le_refl _), b0, b1, Bool.false_eq_true, ite_true, ite_false]
    rw [← LawfulCommRing.left_distrib, LawfulCommRing.add_assoc, two, LawfulCommRing.add_zero, LawfulCommRing.mul_one]

/-- A term as an entry of the row system, in the copy `c`. -/
def entryOf (n cv c : Nat) (e : Ent) : Entry := ⟨2 ^ n * c + e.row, e.side, 2 ^ cv * c + e.word, packOp (opOf e.tag e.arg)⟩

/-- The entries of all the copies. -/
def copies (n cv k : Nat) (es : List Ent) : List Entry := (List.range (2 ^ k)).flatMap fun c => es.map (entryOf n cv c)

/-- The constants of all the copies, side by side in each row. -/
def constEnts (data : Bytes) (C n k N : Nat) : List ConstEntry :=
  (List.range (2 ^ k)).flatMap fun c => (List.range 3).flatMap fun σ => (List.range N).map fun i => ⟨2 ^ n * c + i, σ, 0, constAt data C i σ⟩

/-- A point as a list: six coordinates of the bit, then `m` of the index. -/
def pt (b z : Nat → F) (m : Nat) : List F := (List.range 6).map b ++ (List.range m).map z

theorem pt_low (b z : Nat → F) (m : Nat) : (pt b z m).take 6 = (List.range 6).map b := List.take_left' (by simp)
theorem pt_high (b z : Nat → F) (m : Nat) : (pt b z m).drop 6 = (List.range m).map z := List.drop_left' (by simp)

theorem sumList_mul_right (c : F) {α : Type} (l : List α) (f : α → F) : sumList (l.map fun a => mul (f a) c) = mul (sumList (l.map f)) c := by
  rw [LawfulCommRing.mul_comm, ← sumList_mul_left]
  exact congrArg sumList (List.map_congr_left fun a _ => LawfulCommRing.mul_comm _ _)

/-- **The copies' weight is one copy's times the copies' factor.** The words of a copy take `cv` variables, the copies `k`, and
the `m` above them are bound to zero. -/
theorem copies_weight {γ γ2 : F} {r ρ rI ρW : Nat → F} {n cv k m : Nat} {es : List Ent} (hes : ∀ e ∈ es, e.row < 2 ^ n ∧ e.word < 2 ^ cv) :
    weightOf (copies n cv k es) [one, γ, γ2] (pt r rI (n + k)) (pt ρ ρW (cv + k + m)) =
      mul (eqq (fun j => rI (n + j)) (fun j => ρW (cv + j)) k)
        (sumList (es.map (entW γ γ2 (eqN rI n) (fun x => mul (eqN (fun j => ρW (cv + k + j)) m 0) (eqN ρW cv x)) r ρ))) := by
  unfold weightOf copies
  rw [sumList_flatMap, sumList_range, ← sum_eqq, ← sumTo_mul_fn]
  refine sumTo_congr _ fun c hc => ?_
  rw [List.map_map, ← sumList_mul_left]
  refine congrArg sumList (List.map_congr_left fun e he => ?_)
  obtain ⟨h1, h2⟩ := hes e he
  show Entry.weight _ _ _ _ _ (entryOf n cv c e) = _
  unfold Entry.weight
  simp only [entryOf, pt_low, pt_high, eqN_eqVec, bil_kernel]
  have hw : 2 ^ cv * c + e.word < 2 ^ (cv + k) := by
    have := Nat.mul_le_mul_left (2 ^ cv) (show c + 1 ≤ 2 ^ k from hc)
    rw [Nat.pow_add]; rw [Nat.mul_add] at this; omega
  have e1 := eqN_split ρW (cv + k) hw 0 m
  rw [Nat.mul_zero, Nat.zero_add] at e1
  rw [eqN_split rI n h1 c k, e1, eqN_split ρW cv h2 c k]
  unfold entW sideF
  show _ = mul _ (mul _ (mul (mul (eqN (fun j => ρW (cv + k + j)) m 0) (eqN ρW cv e.word)) _))
  generalize sideW [one, γ, γ2] e.side = s
  generalize eqN rI n e.row = a
  generalize eqN (fun j => rI (n + j)) k c = a'
  generalize eqN ρW cv e.word = b
  generalize eqN (fun j => ρW (cv + j)) k c = b'
  generalize eqN (fun j => ρW (cv + k + j)) m 0 = d
  generalize bil (opOf e.tag e.arg) r ρ = t
  have x := LawfulCommRing.mul_assoc (R := F)
  have y := LawfulCommRing.mul_comm (R := F)
  -- both are the product of the same seven factors
  have l : mul (mul s (mul a a')) (mul (mul (mul b b') d) t) = mul (mul a' b') (mul (mul s a) (mul (mul d b) t)) := by
    calc mul (mul s (mul a a')) (mul (mul (mul b b') d) t)
        = mul (mul (mul s a) a') (mul (mul b' (mul d b)) t) := by rw [← x s a a', y b b', x b' b d, y b d]
      _ = mul (mul s a) (mul a' (mul b' (mul (mul d b) t))) := by rw [x, x b']
      _ = mul (mul s a) (mul (mul a' b') (mul (mul d b) t)) := by rw [← x a' b']
      _ = mul (mul a' b') (mul (mul s a) (mul (mul d b) t)) := by rw [← x, y (mul s a), x]
  exact l

/-- **The copies' constants**: one copy's, since the copies' `eq` weights sum to one. -/
theorem copies_const {data : Bytes} {γ γ2 : F} {r rI : Nat → F} {C n k N : Nat} (hN : N ≤ 2 ^ n) :
    constOf (constEnts data C n k N) [one, γ, γ2] (pt r rI (n + k)) =
      add (constSum data C (eqN rI n) r 0 N) (add (mul γ (constSum data C (eqN rI n) r 1 N)) (mul γ2 (constSum data C (eqN rI n) r 2 N))) := by
  unfold constOf constEnts
  rw [sumList_flatMap, sumList_range]
  have bits : ∀ v, opBits 0 v ((List.range 6).map r) = bitSum (eqN r 6) v 64 := fun v => by
    have g : ∀ m, sumTo (fun dst => if v.testBit dst then eqN r 6 dst else zero) m = bitSum (eqN r 6) v m := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => show add (sumTo _ m) _ = add _ _; rw [ih]
    rw [← g]
    exact sumTo_congr 64 fun dst _ => by
      show (match Dsig.Sheetpan.srcBit 0 dst with | some s => if v.testBit s then eqVec _ dst else zero | none => zero) = _
      rw [show Dsig.Sheetpan.srcBit 0 dst = some dst from rfl]; simp only [eqN_eqVec]
  have one' : ∀ c, sumList (((List.range 3).flatMap fun σ => (List.range N).map fun i => (⟨2 ^ n * c + i, σ, 0, constAt data C i σ⟩ : ConstEntry)).map
      (ConstEntry.weight [one, γ, γ2] ((pt r rI (n + k)).take 6) ((pt r rI (n + k)).drop 6))) =
      mul (eqN (fun j => rI (n + j)) k c) (add (constSum data C (eqN rI n) r 0 N) (add (mul γ (constSum data C (eqN rI n) r 1 N)) (mul γ2 (constSum data C (eqN rI n) r 2 N)))) := fun c => by
    have side : ∀ σ, sumList (((List.range N).map fun i => (⟨2 ^ n * c + i, σ, 0, constAt data C i σ⟩ : ConstEntry)).map
        (ConstEntry.weight [one, γ, γ2] ((pt r rI (n + k)).take 6) ((pt r rI (n + k)).drop 6))) =
        mul (eqN (fun j => rI (n + j)) k c) (mul (sideF γ γ2 σ) (constSum data C (eqN rI n) r σ N)) := fun σ => by
      rw [List.map_map, sumList_range]
      unfold constSum
      rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm _ (sumTo _ N), ← sumTo_mul_fn]
      refine sumTo_congr N fun i hi => ?_
      show ConstEntry.weight _ _ _ _ = _
      unfold ConstEntry.weight
      simp only [pt_low, pt_high, eqN_eqVec, bits]
      rw [eqN_split rI n (Nat.lt_of_lt_of_le hi hN) c k]
      show mul (mul (sideF γ γ2 σ) (mul (eqN rI n i) _)) _ = _
      generalize sideF γ γ2 σ = s
      generalize eqN rI n i = a
      generalize eqN (fun j => rI (n + j)) k c = a'
      generalize bitSum (eqN r 6) (constAt data C i σ) 64 = t
      have x := LawfulCommRing.mul_assoc (R := F)
      have y := LawfulCommRing.mul_comm (R := F)
      calc mul (mul s (mul a a')) t = mul (mul a (mul a' s)) t := by rw [y s, x a a' s]
        _ = mul (mul a t) (mul a' s) := by rw [x, y (mul a' s) t, ← x]
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, sumList_append]
    rw [side 0, side 1, side 2, ← LawfulCommRing.left_distrib, ← LawfulCommRing.left_distrib]
    show mul _ (add (mul one _) _) = _
    rw [LawfulCommRing.one_mul]; rfl
  rw [sumTo_congr _ fun c _ => one' c, sumTo_mul_fn, sum_one, LawfulCommRing.one_mul]

#assert_std_axioms fold_sum bsum_canon copies_weight copies_const

end Dreggference.Evm.KeccakSlab.Run
